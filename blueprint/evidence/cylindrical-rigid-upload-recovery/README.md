# Cylindrical rigid finiteness: upload recovery

This branch preserves exact, already verified Git blobs after the execution workspace disconnected during final publication. **Do not merge this recovery branch.** PR #15 remains the proof branch.

The complete Lean sources are on PR #15 at `481df1b25d8aded0a1f9bfd00cad92abd284899d`. All eleven primary and four auxiliary strict roots passed before the outage. Final certificate collection, independent review, fixed-layout blueprint rebuild and integration-scope checking also completed locally. The exact final local tree is `a940c339537cfed013b03d17bb4c39d078724544` (local commit `0d143823436ae60f153e02cbfde17a895580fefa`).

Forty-seven successfully uploaded blobs are preserved under `objects/`, named by their canonical Git blob SHA-1. `plan.json` records their original paths, the complete expected final delta, and the nine final blobs whose upload remains pending. The final certificate and dependency manifest are among those pending files; this recovery archive is not a replacement certificate.

The two human-readable reports below are exact aliases of preserved blobs:

- [Mathematical report](cylindrical-rigid-report.md)
- [Independent referee](cylindrical-rigid-referee.md)

Their statements about completed validation describe checks performed locally before the outage. The intended Open-to-Conditional blueprint change has not been published to main, and PR #15 must remain a draft until the complete exact final tree is published. The only two remaining mathematical inputs to the finiteness deduction are the original same-selection RelativeChainEnergyIndex and AllStripsRegular assumptions.
