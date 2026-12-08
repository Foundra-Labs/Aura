# Contribute to Foundra Aura

For a bug, include the route or command, what you expected, and what happened. Use a public devnet address or a synthetic fixture when it helps reproduce the result. Report vulnerabilities privately. [Beta feedback](mailto:info@foundralabs.com?subject=Foundra%20Aura%20beta%20feedback) · [Security policy](SECURITY.md)

1. Fork the repository and install Node.js 24 and Elan. Elan reads the Lean version from `lean-toolchain`.
2. Run `npm ci`, then use `npm run pilot:direct` to open the desk at `http://localhost:3000/markets/`.
3. Propose your change from a branch or fork. If you change a wager rule or serialized value, describe its effect on previously signed invites and existing market accounts in the pull request. Maintainers review proposed changes and handle deployment.
4. Run the checks below before opening the pull request. Describe what you verified and include a screenshot for visible app changes.

```sh
npm run test:aura-feeds
npm run test:aura-link
npm run test:official-sources
npm run test:aura-replay
npm run build:aura-proof-market
npm run check:aura-axioms
npm run check:aura-binary
npm run test:aura-proof-market
npm run test:aura-market-desk
npm run build:aura-match
npm run build:aura-order-fill
npm run test:aura-match
npm run test:aura-moneyline
npm run test:aura-rehearsal
```

The venue tests use synthetic fixtures. The wallet tests use LiteSVM, and the hosted beta uses Solana devnet. After installing dependencies, use `npm run verify:aura-market-example -- --replay` to check the recorded settlement without RPC access. Use `npm run verify:aura-market-example` to reread the example on devnet. Both commands are read-only. A new funded browser run needs disposable devnet wallets with test SOL. Keep private keys, API keys, unpublished venue data, and live invite links out of reports and commits.

Start with the funding, reporting, and payout flow before changing the on-chain program. The proof guide lists the account layouts and the scope of each Lean theorem. [Aura proof markets](AURA-PROOF-MARKET.md)
