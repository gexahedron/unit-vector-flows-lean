# V6 dependent-binder repairs and independent review

Baseline: `0cce87a1722ee14416f90dee1ae68d68a1dd68fc`. All candidates are source-only and still require a compiler rerun.

## Owned repairs

`ReferenceMoving` has 90 authenticated `Unknown constant D✝` diagnostics at ten positions in its section-variable prototypes. The repair expands only the exact existing `Model`, `Target`, `incl`, and `Fibre` right-hand sides in those variable types. Imports, options, every public declaration and every proof body remain byte-identical.

`ReferenceAdoption` uses the identical captured-notation pattern. At root authorization, the same mechanical expansion is applied to the later dependent variable types, including the exact existing trace-plane expression in the `C` binder. It preserves both trace proofs, the original weight, original frame/tube and original certificate. No norm instance or new hypothesis is introduced. Its declaration statements and proof bodies remain byte-identical.

## Independent review of other agents' repairs

`MovingIdentity` expands `State × Parameter → Range` to the existing `StripW1p δ planes 4` and `StripLp` definitions, retaining state-first order and the identical fibre norm. No proof or heartbeat change.

`CertifiedMovingIdentity` expands the identical model/target/inclusion aliases and the exact trace-plane expression in both the certificate and section binders. The last captured `Fibre` occurrence in the variable `hReadout` binder is likewise expanded to its exact original right-hand side, `((ℂ × (R² × R²)) × (D → R²))`. This is the sole final change since the previously reviewed candidate. The `F.frame`, `h₀`, `h₁`, `δ`, `Q` and actual `Ψ` remain the same objects. All public declaration statements and proofs are byte-identical.

`CertifiedTransfer` omits exactly the six instances listed as unused by the actual authenticated compiler warning for its first theorem. This removes redundant automatically inserted premises from that lemma rather than adding a hypothesis; it leaves the selected witness and final action contract unchanged. The local 8,000,000-heartbeat limit responds to the reported 3,700,000-heartbeat exhaustion in `realizedRestriction_of_certifiedSection`, without changing any term or tactic. CrossBlock variable aliases are expanded mechanically, and the native form is qualified to its actual owner in `JainFirst/Pairwise/NativeLiftedEdgeCollar.lean` (namespace `JainFirst.Pairwise.GraphTrace`, `abbrev nativeLiftedCollarForm`).

`CertifiedIdentity` makes only the same qualified native-form and CrossBlock variable expansions. No different ambient form, selection, weight, trace plane or operator is substituted.

## Exact candidate hashes

| File | SHA256 | Git blob |
| --- | --- | --- |
| ReferenceMoving.lean | `e185ac08e0d72864e2b94461aa2b72b755e741295b7ca766cd1fb3376f242b76` | `5b97b8c37bc8073e4baed4fd3896eff95f011a57` |
| ReferenceAdoption.lean | `d58444f7e132eaa68e4899920bd03d19ccf2e7bdc7aed0be8d2d718e7c485321` | `1c8e94ae387242ddd304b6434875b35ed5a2e4e4` |
| MovingIdentity.lean | `20a6df14905eda92c98ca91f9e1be46d16cf205990d023140be6534ca54f503e` | `43ef2d55d761ea7fd81441e645d9ba7c29b3a186` |
| CertifiedMovingIdentity.lean | `ae9d00acc8a0ecb790831d811c259616cf3659aaae5611122070c840605b3a14` | `65b596d72b25b6ea39a49df588763825171dfd93` |
| CertifiedTransfer.lean | `55e45973476e73af6f07610083ff43834074e549f97e6e6a385d1ee5a119a81c` | `d40d40f206f75118f319de92ce5a287d7179781f` |
| CertifiedIdentity.lean | `a3cc2dfae1140fb55cf4a4fc37dce8a437faacce5bc1e27bdb450b13df63bc1c` | `f6ace375e5f4665e74d4f094ec7a1a9351ce58da` |

Local before/candidate snapshots and patches are saved under `/workspace/scratch/aa863d75ef25/reference-moving-v6-repair/`. The accompanying JSON records the hashes, unchanged public heads, and four exact proof/declaration-byte checks. No Lean process, inventory edit, commit or publication was performed by this review.
