# Independent aggregate source review for v9

**Source review only. No compilation or proof acceptance is claimed.** The overlay is based on immutable proof `2e643d5d167c11de370b4cca5cc3dbfd63384245`. Publication must supply its new immutable source pin. The original identity-face action remains Open.

## Exact repairs

Only these three Lean files occur in the overlay. Each is byte-identical to the separately frozen and independently reviewed candidate:

| File | Candidate SHA256 |
| --- | --- |
| CertifiedIdentity.lean | `889778cd8acf21f4542f9e281a3859f9fc89c0f95b43e632d2090036ef24419c` |
| CertifiedMovingIdentity.lean | `91b17157fbc601369d0918f7ade5457d7e5462f055eb2089cc6fc1682e3b4bfe` |
| ReferenceGeometry.lean | `ae579c53b9f105892c4b111d7541924e5e0f6869729c17714626046191c04818` |

CertifiedIdentity retains every explicit theorem statement and mathematical premise. Four precise scoped omissions remove the six unused boundary instances and their directly traced wrapper propagation. The proof uses the existing whole-map equality and its homogeneous model-space residual consequence; the continuous-map domain is explicitly `ChordInterval × ChordInterval`.

CertifiedMovingIdentity contains only two insertions of the same scoped omission. Removing them recovers its original source byte-for-byte, including both proof bodies and `include hContinuous hReadout`. This is a signature-cascade repair; that module was blocked in v8.

ReferenceGeometry escapes exactly eleven named-argument labels as `(«planes» := planes)`. Inverse replacement recovers every original byte. The argument still names the same trace planes. No import, resource limit, choice of chart, weight, section or operator is changed.

## Inventory and controls

The public inventory is exactly the old file with only the three source SHA256 strings replaced. The effective fifteen-origin source passes the existing comment/string-stripped prohibited-token and source-declared-head checks. All 81 public heads match the inventory exactly: 66 theorems, 11 definitions, two inductives and two constructors. All 11 public definitions remain in the expanded-definition set. The contribution still requests 15 implementation roots and Audit, 16 fresh roots in total.

Audit, its actual-origin/private/generated enumeration and recursive axiom engine, the runtime verifier, contribution manifest, common controllers and compiler configuration are absent from this overlay and remain unchanged. The unchanged Audit SHA256 is `9e905e85bbcff00068bafe0122995ea00dea9f99715c9ab56109d093c30a3568`; its 81 required name/owner/kind rows match the inventory. No manuscript, blueprint/status or graph-layout change is present.

## Evidence and remaining acceptance

All 179 copied v8-feedback files are byte-identical to the frozen compact evidence packet. The independent v8 review matches published blob `a50b64cc528e59e9e15e3267307f3fdc97269711` on review commit `2ce3f8a39876152719f46918bd7105e4224ba997`.

The prior immutable run supplies 64 successful dependency targets and a successful complete external import boundary, with nine owned incremental passes, two failures and four blocked roots. It supplies no fresh/Audit acceptance for that source or these repairs.

The next immutable revision still requires the unchanged common fresh build, exhaustive actual type/definition and recursive-axiom evidence, runtime verification and independent original-contract review. The reviewed repairs retain the original selected local packet and introduce no new mathematical premise.
