# Final independent manuscript and report review

**Date:** 9 December 2026. **Audited main:** `14389c1bebb71335e2ad8bbecb51409c475c9fc8`. **Reviewer:** local geometry/reuse workstream.

**Result:** the proposed manuscript and final report are suitable for publication as a documentation-only research checkpoint. This review does not certify completion of the geometric proof, accept pending native adapters, or apply the proposed dependency migration.

## Reviewed bytes

The manuscript was inspected at its working paper path. Publication is to preserve these same bytes under `docs/research/v2-simplification-308c/manuscript/`, without modifying the active paper, blueprint or Lean source in this documentation PR.

| Artifact | SHA-256 |
| --- | --- |
| Proposed manuscript TeX | `b1c29075436203f152703c912201c7e5a1590b22dd58f509a1fb44f3109b3b64` |
| Proposed manuscript PDF | `97ff873fa91531b709d558c9a1cd2b6b1e2bfae46f2a44fbc30d83191412f8ee` |
| `round2-report.md` | `bf5a89aa4a2a91128f8b0f4818f542b90564471eae3618a149321e5e7005a55a` |
| Research `README.md` | `43348cf55a0db785a96ef59c8d1acfc9859006225d4ede37b3b631d5558f8ed9` |
| `corrected-closure-round2.json` | `c7bd85480e36f3e281ec9fb9b6d5fcf05bee028b1b420a1910324ab8db0b6961` |
| `corrected-work-ledger-round2.json` | `275edbb7731629b3ffb2d10bd40333500e4bc6d428d7947ff78dcab1004e3d10` |

The PDF metadata independently confirms **54 pages**. The previous 55-page observation concerned an earlier build before the last bibliography entry was kept on the preceding page. No page-count saving is claimed. This final pass rechecked source and PDF metadata; it did not independently repeat the author's full visual inspection or compilation.

## Mathematical and terminology checks

The abstract and introduction state the weaker operator argument directly. The manuscript uses `ker d ⊆ im d` without presupposing square-zero at every graph stage. The displayed intertwining and one-sided homotopy identities have the correct direction for the required implication. The report now states explicitly that `RetractedEdgeComparison` supplies generic algebraic certificates: the remaining geometric producer must instantiate their auxiliary operators and counted comparisons with the actual selected data. The original `StageCounts` and final-Hamiltonian condition are retained.

The vertex lemma explicitly assumes both conservation and the compatible field involution. Its final application invokes both hypotheses. The original characteristic-two rational-function field is retained; the unnecessary universal-ring specialization is removed from this proposed route. The substitution `σ(U_j)=U_j+w_j f₁` fixes `f₁`, exchanges `f₂,f₃`, and is involutive because `f₁(w)=0`.

The chosen chord is explicitly `x₀=C₊(0)`. The independent source comparison recorded in `corrected-ledger-independent-review-round2.md` identifies this exact ordered chord with native `(false,false)`. In the orbit basis, the one diagonal gives `ba=0`, factor exchange gives `b=βσ(a)`, and reversal gives the remaining two vanishing coefficients. The Hamiltonian-sign dictionary and the native matrix transpose preserve that same diagonal; no sign-dependent maximum/minimum naming is needed.

The report accurately distinguishes strip-count operators from differentials, defines relative-homology weights, and records the meaning of closed labelled classes. The ordered triangle is attributed to Smith's homogeneous family and is distinguished from the Chiang Lagrangian. The cobordism has the stated three ends. The marked-disc normalization is described as a rooted coordinate identity, without a norm-invariance, inverse-bound or gluing claim.

## Work accounting and remaining scope

The independent graph review reproduces **779 proposed records: 589 Proved, 180 Open and 10 Conditional**. All eleven added records are conservatively Open. Eight separate source acceptances would yield **172 Open**, equal to the current audited baseline, not a reduction below it. The report labels that calculation hypothetical and attributes intervening baseline improvements to peer work.

The three unfinished added obligations remain explicit: the actual outgoing compact-family attachment, compact endpoint regularity at the retained weight, and the counted compact one-sided retract. The complete local diagonal boundary theorem and the retained ordinary/moving analytic obligations also remain. Existing candidate interpolation data are used only after the actual ordered families and selected members are supplied. The incoming false-end constructors are not represented as an outgoing true-end constructor.

The report distinguishes the narrowing of 37 currently Open ordinary actions from the widening of 73 homotopy actions and their associated analytic attachments. It treats the two retired `pair-square` records as parent and child in one geometric construction. It makes no percentage, person-hour, large workload-reduction or completed-formalization claim.

The recorded successful eight-module hosted check concerns its specified source roots and audit. It is not presented as acceptance of the three separately published native adapters or construction of the remaining geometric witnesses. This review does not independently reconstruct its binary checkpoint.

## Limited review of the public evidence replacement

After automatic publication review rejected a complete runner log containing operational and authentication-permission metadata, the report and README were revised to identify the public evidence as normalized summaries and a selected mathematical audit excerpt. This limited follow-up reviewed those changes without changing the mathematical verdict above.

The three JSON files in `evidence/public/` contain source and qualification hashes, public revision/run identifiers, module names, observed outcomes and explicit acceptance limits. Inspection found no absolute operational paths, authentication/permission fields, credentials, process environment or raw setup commands. `fresh_strict_command_present` stores only a module-to-Boolean observation; it does not contain command text. All nine current source hashes in the hosted summary match the corresponding local source files, and its recorded raw source-binding hash matches the retained original binding file.

The hosted excerpt explicitly says it is selected mathematical audit output and not the complete runner log. The public README and JSON scope fields make the same distinction. The report now accurately records that the compact-weight parent attempt was interrupted in the first existing dependency, with no owned root reached; neither the child exit 247 nor the parent interruption 130 is presented as compiler acceptance or a diagnosed source error. Complete raw evidence remains local and at the original CI runs, without being repackaged into a public archive. The undownloaded binary checkpoint remains an explicit verification limit.

| Reviewed normalized record | SHA-256 |
| --- | --- |
| `evidence/public/hosted-eight-roots.json` | `1d7ed8e5dfbd129f881f92ca10005c3b1afea9da66a66b83d070678e4759404e` |
| `evidence/public/hosted-eight-audit-excerpt.txt` | `2103e2e90e05e81d8dcb3f42c9c3dddd51d36571fe40a8d3fa07eb3c3aca56d4` |
| `evidence/public/native-one-diagonal-local.json` | `7826a6f0442b1195d7ecf92b16dde5e66ee5695fb6e6d575e98ae22f016d95ee` |
| `evidence/public/compact-weight-local.json` | `08a4cf7011da0181627039ac07126da788bf375a9eba7ab22b7c8705bd24574c` |
| `evidence/public/README.md` | `b02fa854b4c20e5edda8f33001676e51f7cba0387778862bfb1779c6ef942c28` |

## Publication boundary

Publish these results as a proposed mathematical route, a source-pinned reuse audit, an unapplied ledger, and an archived proposed manuscript. Keep active-paper adoption, blueprint migration and code acceptance separate. The frozen local geometry note remains at SHA-256 `d7653416d402d0b93908ce088f6774fd54916ea7f278472baf570b7aa163eced`; no further edits were made to it during this final pass.
