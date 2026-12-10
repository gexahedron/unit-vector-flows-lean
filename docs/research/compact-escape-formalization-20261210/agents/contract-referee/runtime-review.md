# Compact escape: actual local runtime contract and axiom acceptance

**ACCEPTED for the exact local runtime original-contract/type/axiom scope.** I independently read both complete actual public types and every actual implementation-origin row from source-qualified strict run `1796898120307960000`, bound to committed source `8e342f9580bfc4bb190da0c334ca77a512af7f0f`. Both original theorem contracts are satisfied, and all three originating declarations use only the standard three recursive axioms. This report does not accept a Linux replay or a whole-project clean build.

## Exact source and runtime binding

The plan names the original escape action, the two owned implementation/audit roots, `whole_project=false`, source commit 8e342f958 and comparison base `61607d9d81dc6be81a988d753e797a2e6d5eaa59`. That commit changes exactly the two Lean files and their single-action manifest. I independently checked their current bytes against the committed Git blobs and the plan/strict-result source hashes:

- Implementation: `5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae`.
- Audit v3: `e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690`.
- Contribution manifest: `000be44cd8526957d2d78747e152f777217194576817d4edc06365cd7b7c65b8`.

The terminal summary has exit 0 and `strict-roots-passed-review-required`. Both strict root records have passed/exit 0, stable inputs, warning-as-error, one worker and 4096 MiB. The receipt records Lean 4.36.0, arm64 Darwin, compiler commit 611c117 and compiler hash a4c5d3df.... Source/commit/log links and command flags were checked here; the separate artifact referee reviews the compiler/import/output physical integrity and inherited external lineage.

The entire actual audit transcript is only 4671 bytes and has SHA-256 `a7a55e88ca083d276dcc5864e1fe76f70a49dea0d64a6b74029b5e691ce44e6b`. Its bytes match the audit strict record, and are preserved verbatim as `actual-audit.log`. The earlier uncommitted diagnostic run is not the source qualification for this acceptance.

## Complete actual public-type reading

There are exactly two `COMPACT_ESCAPE_PUBLIC` rows, both kernel theorem heads owned by CompactEscape, both exported and nonprivate, and both polymorphic in the single actual universe `u_1`. The independent full expected-contract checks report `exact_contract_defeq=true` for both. I read the full actual type strings, preserved without truncation in `actual-public-types.json`, rather than treating their diagnostic fingerprints as contract evidence.

The primary head has arbitrary X with exactly its given TopologicalSpace and FirstCountableTopology. It takes the same c on the nonnegative real half-ray. Its hypothesis quantifies every time sequence whose actual real values tend to infinity, then every strictly increasing natural index map and every candidate point x in X, excluding convergence of that exact composed c sequence in the original neighborhood filter. After that come arbitrary K and IsCompact K. The conclusion is eventual nonmembership in K along the same entire half-ray.

The second head repeats exactly those inputs and concludes an actual T in the nonnegative real half-ray with avoidance for every t≥T. Its bound can depend on K. It does not impose a common bound for all compact sets or silently switch to natural times.

Neither actual type has T2, continuity, an extra regularity/nonemptiness/geometric hypothesis, another topology, a supplied compact-escape modulus, or a separately chosen physical curve. This closes the original generic contract at main 616. Its native consumers still own the exact exclusion premise and receive no boundary-convergence, collar, injective ray, normalization or coverage credit from this generic theorem.

## Exhaustive actual origins and recursive axioms

The transcript contains three distinct `COMPACT_ESCAPE_DECL` rows for one actual implementation owner:

- The two required exported theorem heads above.
- One private, nonexported, internal generated theorem ending `_simp_1_1`, whose complete type is `∀ {a : Prop}, Eq.{1} (¬¬a) a`.

The generated helper is included in the actual-origin scan and is auxiliary, not a third public theorem or blueprint action. All three rows are kernel theorems, safe and nonpartial, and each recursive axiom list is exactly Quot.sound, Classical.choice and propext. No sorry or extra axiom is present in the accepted all-origin audit. The original source-stage safety/closedness checks and v3 universe repair are unchanged at the source hash bound by these receipts.

The actual SUMMARY agrees with the rows: one owner, three declarations, one private/internal auxiliary, two exported/required theorem heads and the same three distinct axioms. AUDIT_SCOPE reports zero audit-local declarations visible before this command finishes; it explicitly gives audit-local machinery no mathematical credit and does not claim later audit compiler helpers are implementation declarations. I do not inflate implementation coverage or theorem credit with that metaprogram machinery.

## Scope and reproducibility

`review_runtime.py` independently checks the committed source/manifest and exact original action, parses and cross-checks every actual public/origin/summary/scope row, verifies both strict statuses and log hashes, and emits this review packet. `runtime-review.json` contains complete original-contract readout, actual rows and source/receipt bindings. These checks were run without Lean, a build, network, model consultation or changes outside this owned report directory.

This is source-qualified local Mac original-contract/type/axiom acceptance. At the task brief, hosted Linux run 48524277770 was queued; no Linux outcome or receipt was inspected or accepted in this review. Import/output integrity and external dependency lineage remain the separate artifact review's explicit scope. The driver itself correctly records compiler results as requiring independent review; this report supplies its original-contract and actual-audit component. It does not change canonical status or claim publication/merge completion.
