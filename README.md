# foker su is gal

Texas Hold'em for up to 10 friends. Chips only: the app records buy-ins and shows who owes who. Settle up yourselves (GCash/cash).

## Run on your laptop
1. Install Node.js (nodejs.org, LTS).
2. In this folder: `npm install` then `npm start`
3. Open http://localhost:3000

## Put it online free (Render)
1. Upload this folder to a new GitHub repository.
2. On render.com: New > Web Service > pick the repo.
3. Build command: `npm install`  Start command: `npm start`  Instance: Free.
4. Share the onrender.com link with your friends.

Note: tables live in the server's memory. If the server restarts or sleeps, open tables are lost, so copy the results at the end of each session.
