// Barkada Poker — Texas Hold'em for friends, chips + who-owes-who ledger.
// No real money moves through this app: it only records buy-ins and shows the settle-up.
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const MAX_SEATS = 10;
const D = process.env.FAST ? 0.005 : 1; // test speed-up
const rid = (n = 8) => crypto.randomBytes(n).toString('hex');

/* ---------------- cards & hand evaluation ---------------- */
const RANKS = '23456789TJQKA';
const SUITS = 'shdc';
function newDeck() {
  const d = [];
  for (const r of RANKS) for (const s of SUITS) d.push(r + s);
  for (let i = d.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [d[i], d[j]] = [d[j], d[i]]; }
  return d;
}
const rv = c => RANKS.indexOf(c[0]) + 2;
const CAT = ['High card', 'Pair', 'Two pair', 'Three of a kind', 'Straight', 'Flush', 'Full house', 'Four of a kind', 'Straight flush'];
function score5(cs) {
  const v = cs.map(rv).sort((a, b) => b - a);
  const flush = cs.every(c => c[1] === cs[0][1]);
  const uniq = [...new Set(v)];
  let straightHigh = 0;
  if (uniq.length === 5) {
    if (v[0] - v[4] === 4) straightHigh = v[0];
    else if (v[0] === 14 && v[1] === 5) straightHigh = 5; // wheel
  }
  const cnt = {}; v.forEach(x => cnt[x] = (cnt[x] || 0) + 1);
  const groups = Object.entries(cnt).map(([r, c]) => [c, +r]).sort((a, b) => b[0] - a[0] || b[1] - a[1]);
  const byGroup = groups.map(g => g[1]);
  if (straightHigh && flush) return [8, straightHigh];
  if (groups[0][0] === 4) return [7, ...byGroup];
  if (groups[0][0] === 3 && groups[1][0] === 2) return [6, ...byGroup];
  if (flush) return [5, ...v];
  if (straightHigh) return [4, straightHigh];
  if (groups[0][0] === 3) return [3, ...byGroup];
  if (groups[0][0] === 2 && groups[1][0] === 2) return [2, ...byGroup];
  if (groups[0][0] === 2) return [1, ...byGroup];
  return [0, ...v];
}
const cmp = (a, b) => { for (let i = 0; i < Math.max(a.length, b.length); i++) { const d = (a[i] || 0) - (b[i] || 0); if (d) return d; } return 0; };
function best7(cards) {
  let best = null, bestCards = null;
  for (let a = 0; a < cards.length; a++) for (let b = a + 1; b < cards.length; b++) {
    const five = cards.filter((_, i) => i !== a && i !== b);
    const s = score5(five);
    if (!best || cmp(s, best) > 0) { best = s; bestCards = five; }
  }
  return { score: best, name: CAT[best[0]], cards: bestCards };
}

/* ---------------- tables ---------------- */
const tables = new Map();
function makeCode() { let c; do { c = Array.from({ length: 5 }, () => 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[crypto.randomInt(32)]).join(''); } while (tables.has(c)); return c; }
const now = () => Date.now();

function createTable(settings) {
  const t = {
    code: makeCode(), hostId: null,
    settings: {
      minBuyIn: clampInt(settings.minBuyIn, 20, 1e7, 500),
      sb: clampInt(settings.sb, 1, 1e6, 5),
      bb: clampInt(settings.bb, 1, 1e6, 10),
      turnSec: clampInt(settings.turnSec, 10, 120, 30),
      autoApprove: !!settings.autoApprove,
      allowStraddle: settings.allowStraddle === undefined ? true : !!settings.allowStraddle,
      timeBankSec: clampInt(settings.timeBankSec, 0, 120, 30),
      bankRefillSec: 4,
    },
    seats: Array(MAX_SEATS).fill(null),
    players: new Map(), // pid -> player
    ledger: [], hand: null, dealer: -1, handNo: 0, paused: false, ended: false, settlement: null,
    lastResult: null, timers: {}, created: now(), touched: now(), log: [], chat: [], chatSeq: 0,
  };
  if (t.settings.bb < t.settings.sb) t.settings.bb = t.settings.sb * 2;
  tables.set(t.code, t);
  return t;
}
function clampInt(v, lo, hi, d) { v = Math.floor(Number(v)); return Number.isFinite(v) ? Math.min(hi, Math.max(lo, v)) : d; }
function cleanName(n) { return String(n || '').replace(/[^\p{L}\p{N} ._'-]/gu, '').trim().slice(0, 16) || 'Player'; }

function addLog(t, msg) { t.log.push({ t: now(), msg }); if (t.log.length > 60) t.log.shift(); }
function addLedger(t, p, type, amount) { t.ledger.push({ t: now(), pid: p.pid, name: p.name, type, amount }); }

function seatOf(t, pid) { return t.seats.indexOf(pid); }
function eligible(t) {
  return t.seats.map((pid, i) => ({ pid, i })).filter(x => {
    if (!x.pid) return false; const p = t.players.get(x.pid);
    return p && p.stack > 0 && !p.sittingOut;
  });
}

/* ---------------- hand flow ---------------- */
function nextSeat(t, from, pred) {
  for (let k = 1; k <= MAX_SEATS; k++) { const i = (from + k) % MAX_SEATS; if (t.seats[i] && pred(t.seats[i], i)) return i; }
  return -1;
}
function applyPendingBuyIns(t) {
  for (const p of t.players.values()) if (p.approvedPending > 0) { p.stack += p.approvedPending; p.approvedPending = 0; }
}
function startHand(t) {
  clearTimeout(t.timers.next);
  if (t.hand || t.paused || t.ended) return;
  applyPendingBuyIns(t);
  const el = eligible(t);
  if (el.length < 2) { broadcast(t); return; }
  const inSet = new Set(el.map(x => x.pid));
  t.dealer = nextSeat(t, t.dealer < 0 ? MAX_SEATS - 1 : t.dealer, pid => inSet.has(pid));
  const headsUp = el.length === 2;
  const sbSeat = headsUp ? t.dealer : nextSeat(t, t.dealer, pid => inSet.has(pid));
  const bbSeat = nextSeat(t, sbSeat, pid => inSet.has(pid));
  const deck = newDeck();
  const h = {
    no: ++t.handNo, deck, board: [], hole: {}, inHand: [...inSet], folded: new Set(), allin: new Set(),
    contrib: {}, roundBet: {}, currentBet: 0, minRaise: t.settings.bb, acted: new Set(), street: 'preflop',
    sbSeat, bbSeat, straddleSeat: -1, toAct: -1, turnEnds: 0, showdown: null,
  };
  for (const pid of h.inHand) { h.contrib[pid] = 0; h.roundBet[pid] = 0; h.hole[pid] = [deck.pop(), deck.pop()]; }
  // refill time banks a little each hand, up to the max
  const bankMax = t.settings.timeBankSec * 1000;
  for (const p of t.players.values()) p.bank = Math.min(bankMax, (p.bank || 0) + t.settings.bankRefillSec * 1000);
  t.hand = h; t.lastResult = null;
  post(t, t.seats[sbSeat], t.settings.sb);
  post(t, t.seats[bbSeat], t.settings.bb);
  h.currentBet = Math.max(h.roundBet[t.seats[sbSeat]], h.roundBet[t.seats[bbSeat]]);
  h.minRaise = t.settings.bb;
  // live straddle: UTG player (left of BB) may post 2x BB before cards are acted on
  let afterBlinds = bbSeat;
  if (t.settings.allowStraddle && !headsUp) {
    const utg = nextSeat(t, bbSeat, pid => inSet.has(pid));
    if (utg >= 0 && t.players.get(t.seats[utg]).straddleNext && t.players.get(t.seats[utg]).stack > 0) {
      const strdPid = t.seats[utg];
      post(t, strdPid, t.settings.bb * 2);
      h.straddleSeat = utg;
      h.currentBet = Math.max(h.currentBet, h.roundBet[strdPid]);
      h.minRaise = t.settings.bb;
      afterBlinds = utg; // action starts left of the straddle; straddler acts last with option
      addLog(t, `${t.players.get(strdPid).name} straddled ₱${t.settings.bb * 2}`);
    }
  }
  addLog(t, `Hand #${h.no} started`);
  h.toAct = firstToAct(t, afterBlinds);
  advanceIfNeeded(t);
}
function post(t, pid, amt) {
  const p = t.players.get(pid), h = t.hand;
  const a = Math.min(amt, p.stack);
  p.stack -= a; h.roundBet[pid] += a; h.contrib[pid] += a;
  if (p.stack === 0) h.allin.add(pid);
}
const live = (t, pid) => t.hand.inHand.includes(pid) && !t.hand.folded.has(pid);
const canAct = (t, pid) => live(t, pid) && !t.hand.allin.has(pid);
function firstToAct(t, after) { return nextSeat(t, after, pid => canAct(t, pid)); }

function roundComplete(t) {
  const h = t.hand;
  const actors = h.inHand.filter(pid => canAct(t, pid));
  return actors.every(pid => h.acted.has(pid) && h.roundBet[pid] === h.currentBet);
}
function advanceIfNeeded(t) {
  const h = t.hand; if (!h) return;
  const liveP = h.inHand.filter(pid => live(t, pid));
  if (liveP.length === 1) return finishHand(t, liveP);
  const actors = h.inHand.filter(pid => canAct(t, pid));
  const done = actors.length === 0 || roundComplete(t);
  if (done) return nextStreet(t);
  if (h.toAct < 0 || !canAct(t, t.seats[h.toAct])) h.toAct = firstToAct(t, h.toAct < 0 ? t.dealer : h.toAct);
  startTurnTimer(t);
  broadcast(t);
}
function nextStreet(t) {
  const h = t.hand;
  for (const pid of h.inHand) h.roundBet[pid] = 0;
  h.currentBet = 0; h.minRaise = t.settings.bb; h.acted.clear();
  if (h.street === 'preflop') { h.deck.pop(); h.board.push(h.deck.pop(), h.deck.pop(), h.deck.pop()); h.street = 'flop'; }
  else if (h.street === 'flop') { h.deck.pop(); h.board.push(h.deck.pop()); h.street = 'turn'; }
  else if (h.street === 'turn') { h.deck.pop(); h.board.push(h.deck.pop()); h.street = 'river'; }
  else return showdown(t);
  const actors = h.inHand.filter(pid => canAct(t, pid));
  if (actors.length <= 1) { // nobody left to bet: run it out with a short pause for drama
    h.toAct = -1; clearTimeout(t.timers.turn); broadcast(t);
    t.timers.run = setTimeout(() => nextStreet(t), 1200 * D);
    return;
  }
  h.toAct = firstToAct(t, t.dealer);
  startTurnTimer(t);
  broadcast(t);
}
function sidePots(t) {
  const h = t.hand;
  const levels = [...new Set(h.inHand.map(pid => h.contrib[pid]).filter(x => x > 0))].sort((a, b) => a - b);
  const pots = []; let prev = 0;
  for (const lvl of levels) {
    let amount = 0;
    for (const pid of h.inHand) amount += Math.max(0, Math.min(h.contrib[pid], lvl) - prev);
    const eligibleP = h.inHand.filter(pid => live(t, pid) && h.contrib[pid] >= lvl);
    if (amount > 0) {
      if (eligibleP.length === 0 && pots.length) pots[pots.length - 1].amount += amount; // dead money
      else pots.push({ amount, eligible: eligibleP });
    }
    prev = lvl;
  }
  // merge pots with identical eligibility
  const merged = [];
  for (const p of pots) { const last = merged[merged.length - 1]; if (last && last.eligible.join() === p.eligible.join()) last.amount += p.amount; else merged.push({ ...p }); }
  return merged;
}
function orderFromDealer(t, pids) { // for odd chips: first seat left of the dealer gets it
  return [...pids].sort((a, b) => ((seatOf(t, a) - t.dealer + MAX_SEATS - 1) % MAX_SEATS) - ((seatOf(t, b) - t.dealer + MAX_SEATS - 1) % MAX_SEATS));
}
function showdown(t) {
  const h = t.hand;
  while (h.board.length < 5) h.board.push(h.deck.pop());
  const liveP = h.inHand.filter(pid => live(t, pid));
  const evals = {}; for (const pid of liveP) evals[pid] = best7([...h.hole[pid], ...h.board]);
  const pots = sidePots(t), won = {}, potResults = [];
  pots.forEach((pot, idx) => {
    let best = null, winners = [];
    for (const pid of pot.eligible) { const c = best ? cmp(evals[pid].score, best) : 1; if (c > 0) { best = evals[pid].score; winners = [pid]; } else if (c === 0) winners.push(pid); }
    const share = Math.floor(pot.amount / winners.length); let odd = pot.amount - share * winners.length;
    for (const pid of orderFromDealer(t, winners)) { won[pid] = (won[pid] || 0) + share + (odd-- > 0 ? 1 : 0); }
    potResults.push({ label: idx === 0 ? 'Main pot' : `Side pot ${idx}`, amount: pot.amount, winners: winners.map(pid => ({ pid, name: t.players.get(pid).name, hand: evals[pid].name })) });
  });
  for (const [pid, amt] of Object.entries(won)) t.players.get(pid).stack += amt;
  const reveal = {}; for (const pid of liveP) reveal[pid] = { cards: h.hole[pid], hand: evals[pid].name, best: evals[pid].cards };
  t.lastResult = { no: h.no, board: h.board, pots: potResults, reveal, won };
  potResults.forEach(p => addLog(t, `${p.winners.map(w => w.name).join(' & ')} won ₱${p.amount} (${p.winners[0].hand})`));
  endHand(t);
}
function finishHand(t, [winner]) {
  const h = t.hand;
  const total = Object.values(h.contrib).reduce((a, b) => a + b, 0);
  t.players.get(winner).stack += total;
  t.lastResult = { no: h.no, board: h.board, pots: [{ label: 'Pot', amount: total, winners: [{ pid: winner, name: t.players.get(winner).name, hand: 'Everyone folded' }] }], reveal: {}, won: { [winner]: total } };
  addLog(t, `${t.players.get(winner).name} won ₱${total}`);
  endHand(t);
}
function endHand(t) {
  clearTimeout(t.timers.turn); clearTimeout(t.timers.run);
  t.hand = null;
  for (const p of t.players.values()) {
    if (p.leaveAfterHand) doCashOut(t, p);
  }
  applyPendingBuyIns(t);
  broadcast(t);
  t.timers.next = setTimeout(() => startHand(t), t.lastResult && Object.keys(t.lastResult.reveal).length ? 7000 * D : 3500 * D);
}
function startTurnTimer(t) {
  clearTimeout(t.timers.turn);
  const h = t.hand; if (!h || h.toAct < 0) return;
  const pid = t.seats[h.toAct], p = t.players.get(pid);
  const secs = p.connected ? t.settings.turnSec : 5;
  h.bankActive = false; h.turnStart = now();
  h.turnEnds = now() + secs * 1000;
  t.timers.turn = setTimeout(() => timerFired(t, pid, false), secs * 1000);
}
function timerFired(t, pid, bankPhase) {
  const h = t.hand; if (!h || t.seats[h.toAct] !== pid) return;
  const p = t.players.get(pid);
  // after the normal clock runs out, dip into the player's time bank if they have one and are connected
  if (!bankPhase && p.connected && (p.bank || 0) > 0) {
    h.bankActive = true; h.bankStart = now();
    h.turnEnds = now() + p.bank;
    broadcast(t);
    t.timers.turn = setTimeout(() => timerFired(t, pid, true), p.bank);
    return;
  }
  if (bankPhase) p.bank = 0; // used it all up
  const toCall = h.currentBet - h.roundBet[pid];
  act(t, pid, { type: toCall > 0 ? 'fold' : 'check' }, true);
  p.timeouts = (p.timeouts || 0) + 1;
  if (p.timeouts >= 2) { p.sittingOut = true; addLog(t, `${p.name} is sitting out (timed out)`); broadcast(t); }
}
function act(t, pid, a, auto = false) {
  const h = t.hand;
  if (!h || t.seats[h.toAct] !== pid || !canAct(t, pid)) return 'Not your turn';
  const p = t.players.get(pid);
  if (!auto) p.timeouts = 0;
  if (!auto && h.bankActive) { p.bank = Math.max(0, (p.bank || 0) - (now() - h.bankStart)); h.bankActive = false; }
  const toCall = h.currentBet - h.roundBet[pid];
  const putIn = n => { p.stack -= n; h.roundBet[pid] += n; h.contrib[pid] += n; if (p.stack === 0) h.allin.add(pid); };
  switch (a.type) {
    case 'fold': h.folded.add(pid); break;
    case 'check': if (toCall > 0) return 'You can’t check, there’s a bet'; break;
    case 'call': if (toCall <= 0) return 'Nothing to call'; putIn(Math.min(toCall, p.stack)); break;
    case 'raise': case 'allin': {
      const maxTo = h.roundBet[pid] + p.stack;
      let to = a.type === 'allin' ? maxTo : clampInt(a.amount, 0, maxTo, 0);
      const minTo = h.currentBet + h.minRaise;
      if (to < minTo && to < maxTo) return `Minimum raise is to ₱${minTo}`;
      if (to <= h.currentBet) { // all-in for less than a call
        if (to <= h.roundBet[pid]) return 'Invalid amount';
        putIn(to - h.roundBet[pid]); break;
      }
      const raiseBy = to - h.currentBet;
      putIn(to - h.roundBet[pid]);
      if (raiseBy >= h.minRaise) h.minRaise = raiseBy;
      h.currentBet = to;
      h.acted.clear();
      break;
    }
    default: return 'Unknown action';
  }
  h.acted.add(pid);
  const label = { fold: 'folds', check: 'checks', call: 'calls', raise: `raises to ₱${h.roundBet[pid]}`, allin: `is ALL IN (₱${h.roundBet[pid]})` }[a.type];
  h.lastAction = { pid, text: (auto ? '(auto) ' : '') + label, at: now() };
  h.toAct = nextSeat(t, h.toAct, q => canAct(t, q));
  advanceIfNeeded(t);
  return null;
}

/* ---------------- buy-ins, leaving, settling ---------------- */
function requestBuyIn(t, p, amount) {
  if (t.ended) return 'Session has ended';
  const first = p.totalBuyIn === 0;
  amount = clampInt(amount, 1, 1e8, 0);
  if (first && amount < t.settings.minBuyIn) return `Minimum buy-in is ₱${t.settings.minBuyIn}`;
  if (!first && amount < Math.ceil(t.settings.minBuyIn / 2)) return `Minimum rebuy is ₱${Math.ceil(t.settings.minBuyIn / 2)}`;
  if (p.pid === t.hostId || t.settings.autoApprove) return approveBuyIn(t, p, amount);
  p.pendingBuyIn = amount; addLog(t, `${p.name} requested a ₱${amount} buy-in`); broadcast(t); return null;
}
function approveBuyIn(t, p, amount) {
  p.pendingBuyIn = 0; p.totalBuyIn += amount; p.cashedOut = null;
  addLedger(t, p, p.totalBuyIn === amount ? 'Buy-in' : 'Rebuy', amount);
  const inHand = t.hand && t.hand.inHand.includes(p.pid);
  if (inHand) p.approvedPending += amount; else p.stack += amount;
  p.sittingOut = false;
  addLog(t, `${p.name} bought in ₱${amount}${inHand ? ' (added after this hand)' : ''}`);
  broadcast(t);
  if (!t.hand) { clearTimeout(t.timers.next); t.timers.next = setTimeout(() => startHand(t), 1500 * D); }
  return null;
}
function doCashOut(t, p) {
  p.leaveAfterHand = false;
  const s = seatOf(t, p.pid); if (s >= 0) t.seats[s] = null;
  p.cashedOut = (p.cashedOut || 0) + p.stack + p.approvedPending;
  if (p.stack + p.approvedPending > 0 || p.totalBuyIn) addLedger(t, p, 'Cash out', p.stack + p.approvedPending);
  addLog(t, `${p.name} left with ₱${p.stack + p.approvedPending}`);
  p.stack = 0; p.approvedPending = 0; p.seated = false;
}
function results(t) { // net per player: chips now (or cashed out) minus total bought in
  const rows = [];
  for (const p of t.players.values()) {
    if (!p.totalBuyIn) continue;
    const chips = p.stack + p.approvedPending + (p.cashedOut || 0);
    rows.push({ pid: p.pid, name: p.name, buyIn: p.totalBuyIn, chips, net: chips - p.totalBuyIn });
  }
  return rows.sort((a, b) => b.net - a.net);
}
function settle(rows) { // fewest transfers: biggest loser pays biggest winner first
  const cred = rows.filter(r => r.net > 0).map(r => ({ ...r, left: r.net }));
  const debt = rows.filter(r => r.net < 0).map(r => ({ ...r, left: -r.net }));
  const out = [];
  while (cred.length && debt.length) {
    cred.sort((a, b) => b.left - a.left); debt.sort((a, b) => b.left - a.left);
    const c = cred[0], d = debt[0], amt = Math.min(c.left, d.left);
    out.push({ from: d.name, to: c.name, amount: amt });
    c.left -= amt; d.left -= amt;
    if (!c.left) cred.shift(); if (!d.left) debt.shift();
  }
  return out;
}

/* ---------------- views ---------------- */
function viewFor(t, me) {
  const h = t.hand;
  const seats = t.seats.map((pid, i) => {
    if (!pid) return null; const p = t.players.get(pid);
    return {
      i, pid, name: p.name, stack: p.stack, connected: p.connected, sittingOut: p.sittingOut, host: pid === t.hostId,
      inHand: !!(h && h.inHand.includes(pid)), folded: !!(h && h.folded.has(pid)), allin: !!(h && h.allin.has(pid)),
      bet: h ? h.roundBet[pid] || 0 : 0, hasCards: !!(h && h.inHand.includes(pid) && !h.folded.has(pid)),
      pending: p.approvedPending, leaving: p.leaveAfterHand, bank: Math.round((p.bank || 0) / 1000),
      straddle: !!(h && h.straddleSeat === i),
    };
  });
  let hand = null, you = null;
  if (h) {
    const pot = Object.values(h.contrib).reduce((a, b) => a + b, 0);
    hand = { no: h.no, board: h.board, street: h.street, pot, toAct: h.toAct, turnEnds: h.turnEnds, bankActive: !!h.bankActive, dealer: t.dealer, sb: h.sbSeat, bb: h.bbSeat, straddleSeat: h.straddleSeat, currentBet: h.currentBet, lastAction: h.lastAction ? { ...h.lastAction, seat: seatOf(t, h.lastAction.pid) } : null };
  }
  if (me) {
    const p = t.players.get(me);
    you = { pid: me, name: p.name, seat: seatOf(t, me), host: me === t.hostId, stack: p.stack, totalBuyIn: p.totalBuyIn, pendingBuyIn: p.pendingBuyIn, approvedPending: p.approvedPending, sittingOut: p.sittingOut, leaving: p.leaveAfterHand, bank: Math.round((p.bank || 0) / 1000), straddleNext: !!p.straddleNext };
    if (h && h.hole[me]) you.cards = h.hole[me];
    if (h && t.seats[h.toAct] === me && canAct(t, me)) {
      const toCall = h.currentBet - h.roundBet[me];
      const maxTo = h.roundBet[me] + p.stack;
      you.turn = { toCall: Math.min(toCall, p.stack), canCheck: toCall <= 0, minTo: Math.min(h.currentBet + h.minRaise, maxTo), maxTo, potNow: hand.pot, canRaise: maxTo > h.currentBet };
    }
  }
  const pend = [...t.players.values()].filter(p => p.pendingBuyIn > 0).map(p => ({ pid: p.pid, name: p.name, amount: p.pendingBuyIn }));
  const rows = results(t);
  return {
    type: 'state', now: now(), code: t.code, settings: t.settings, seats, hand, you, paused: t.paused, ended: t.ended,
    last: t.lastResult ? { ...t.lastResult, reveal: Object.fromEntries(Object.entries(t.lastResult.reveal).map(([pid, r]) => [seatOf(t, pid), { ...r, name: t.players.get(pid).name }])) } : null,
    pending: me === t.hostId ? pend : [], results: rows, settlement: t.ended ? t.settlement : settle(rows),
    ledger: t.ledger.slice(-80), log: t.log.slice(-25), chat: t.chat.slice(-30), hostName: t.players.get(t.hostId)?.name,
  };
}
function broadcast(t) {
  t.touched = now();
  for (const p of t.players.values()) for (const ws of p.sockets) if (ws.readyState === 1) ws.send(JSON.stringify(viewFor(t, p.pid)));
}

/* ---------------- networking ---------------- */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.webmanifest': 'application/manifest+json', '.svg': 'image/svg+xml' };
const server = http.createServer((req, res) => {
  let u = decodeURIComponent(req.url.split('?')[0]);
  if (u === '/health') { res.end('ok'); return; }
  if (u === '/' || /^\/t\/[A-Z0-9]+$/i.test(u)) u = '/index.html';
  const ALLOWED = new Set(['/index.html', '/manifest.webmanifest', '/icon-192.png', '/icon-512.png']);
  if (!ALLOWED.has(u)) { res.writeHead(404); res.end('Not found'); return; }
  const f = path.join(__dirname, u.slice(1));
  fs.readFile(f, (e, data) => {
    if (e) { res.writeHead(404); res.end('Not found'); return; }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream', 'Cache-Control': 'no-cache' });
    res.end(data);
  });
});
const wss = new WebSocketServer({ server, maxPayload: 4096 });

wss.on('connection', ws => {
  ws.isAlive = true; ws.on('pong', () => ws.isAlive = true);
  let t = null, p = null;
  const err = m => ws.send(JSON.stringify({ type: 'error', msg: m }));
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (m.type === 'create') {
      t = createTable(m.settings || {});
      p = newPlayer(t, m.name); t.hostId = p.pid; p.sockets.add(ws);
      ws.send(JSON.stringify({ type: 'joined', code: t.code, token: p.token }));
      addLog(t, `${p.name} created the table`); broadcast(t); return;
    }
    if (m.type === 'join') {
      const tt = tables.get(String(m.code || '').toUpperCase());
      if (!tt) return err('Table not found. Check the code.');
      t = tt;
      p = [...t.players.values()].find(x => x.token === m.token) || null;
      if (!p) {
        if (t.ended) return err('This session has ended.');
        if ([...t.players.values()].some(x => x.name.toLowerCase() === cleanName(m.name).toLowerCase())) return err('That name is taken at this table. Pick another.');
        p = newPlayer(t, m.name); addLog(t, `${p.name} joined`);
      }
      p.sockets.add(ws); p.connected = true;
      ws.send(JSON.stringify({ type: 'joined', code: t.code, token: p.token }));
      broadcast(t); return;
    }
    if (!t || !p) return;
    const isHost = p.pid === t.hostId;
    let e = null;
    switch (m.type) {
      case 'sit': {
        if (t.ended) { e = 'Session has ended'; break; }
        if (seatOf(t, p.pid) >= 0) break;
        const s = clampInt(m.seat, 0, MAX_SEATS - 1, -1);
        if (s < 0 || t.seats[s]) { e = 'Seat taken'; break; }
        t.seats[s] = p.pid; p.seated = true; p.sittingOut = false;
        addLog(t, `${p.name} sat down`);
        if (m.buyIn) e = requestBuyIn(t, p, m.buyIn);
        broadcast(t); if (!t.hand) { clearTimeout(t.timers.next); t.timers.next = setTimeout(() => startHand(t), 1500 * D); }
        break;
      }
      case 'buyin': if (seatOf(t, p.pid) < 0) { e = 'Take a seat first'; break; } e = requestBuyIn(t, p, m.amount); break;
      case 'act': e = act(t, p.pid, { type: m.action, amount: m.amount }); break;
      case 'sitout': p.sittingOut = !!m.on; if (!m.on) p.timeouts = 0; broadcast(t); if (!t.hand) startHand(t); break;
      case 'straddle': p.straddleNext = !!m.on; broadcast(t); break;
      case 'chat': {
        const n0 = now();
        if (n0 - (p.lastChat || 0) < 350) break; p.lastChat = n0;
        const txt = String(m.text || '').replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, 140);
        if (!txt) break;
        t.chat.push({ id: ++t.chatSeq, pid: p.pid, name: p.name, text: txt, t: n0 });
        if (t.chat.length > 60) t.chat.shift();
        broadcast(t); break;
      }
      case 'leave': {
        const s = seatOf(t, p.pid); if (s < 0) break;
        if (t.hand && t.hand.inHand.includes(p.pid)) {
          if (t.seats[t.hand.toAct] === p.pid) act(t, p.pid, { type: 'fold' });
          else if (canAct(t, p.pid)) { t.hand.folded.add(p.pid); advanceIfNeeded(t); }
          if (t.hand && t.hand.inHand.includes(p.pid)) { p.leaveAfterHand = true; broadcast(t); break; }
        }
        doCashOut(t, p); broadcast(t); break;
      }
      // host controls
      case 'approve': if (!isHost) break; { const q = t.players.get(m.pid); if (q && q.pendingBuyIn) e = approveBuyIn(t, q, q.pendingBuyIn); } break;
      case 'deny': if (!isHost) break; { const q = t.players.get(m.pid); if (q) { q.pendingBuyIn = 0; broadcast(t); } } break;
      case 'pause': if (!isHost) break; t.paused = !!m.on; addLog(t, t.paused ? 'Host paused the game (after this hand)' : 'Game resumed'); broadcast(t); if (!t.paused) startHand(t); break;
      case 'settings': if (!isHost) break;
        t.settings.sb = clampInt(m.sb, 1, 1e6, t.settings.sb); t.settings.bb = Math.max(t.settings.sb, clampInt(m.bb, 1, 1e6, t.settings.bb));
        t.settings.minBuyIn = clampInt(m.minBuyIn, 20, 1e7, t.settings.minBuyIn); t.settings.turnSec = clampInt(m.turnSec, 10, 120, t.settings.turnSec);
        if (m.timeBankSec !== undefined) t.settings.timeBankSec = clampInt(m.timeBankSec, 0, 120, t.settings.timeBankSec);
        if (m.allowStraddle !== undefined) t.settings.allowStraddle = !!m.allowStraddle;
        t.settings.autoApprove = !!m.autoApprove; addLog(t, `Blinds now ₱${t.settings.sb}/₱${t.settings.bb} (from next hand)`); broadcast(t); break;
      case 'kick': if (!isHost) break; { const q = t.players.get(m.pid); if (q && q.pid !== t.hostId) { if (t.hand && t.hand.inHand.includes(q.pid)) { q.leaveAfterHand = true; if (canAct(t, q.pid)) { if (t.seats[t.hand.toAct] === q.pid) act(t, q.pid, { type: 'fold' }); else { t.hand.folded.add(q.pid); advanceIfNeeded(t); } } } else doCashOut(t, q); broadcast(t); } } break;
      case 'end': if (!isHost) break;
        if (t.hand) { t.paused = true; e = 'Paused. Ending the session after this hand finishes — tap End again then.'; broadcast(t); break; }
        t.ended = true; clearTimeout(t.timers.next);
        t.settlement = settle(results(t)); addLog(t, 'Host ended the session'); broadcast(t); break;
    }
    if (e) err(e);
  });
  ws.on('close', () => {
    if (!p) return; p.sockets.delete(ws);
    if (p.sockets.size === 0) { p.connected = false; if (t) { broadcast(t); if (t.hand && t.seats[t.hand.toAct] === p.pid) startTurnTimer(t); } }
  });
});
function newPlayer(t, name) {
  const p = { pid: rid(6), token: rid(16), name: cleanName(name), stack: 0, totalBuyIn: 0, pendingBuyIn: 0, approvedPending: 0, cashedOut: null, sittingOut: false, connected: true, sockets: new Set(), timeouts: 0, seated: false, bank: t.settings.timeBankSec * 1000, straddleNext: false, lastChat: 0 };
  t.players.set(p.pid, p); return p;
}
setInterval(() => { // keep connections alive; drop idle tables after 12h
  wss.clients.forEach(ws => { if (!ws.isAlive) return ws.terminate(); ws.isAlive = false; ws.ping(); });
  for (const [code, t] of tables) if (now() - t.touched > 12 * 3600e3) { Object.values(t.timers).forEach(clearTimeout); tables.delete(code); }
}, 30000);

server.listen(PORT, () => console.log('Barkada Poker on :' + PORT));
module.exports = { best7, score5, cmp, settle };
