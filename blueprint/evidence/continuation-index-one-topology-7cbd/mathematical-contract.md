# Fixed-K compactification: exact retained-index topology and collar assembly

Audit baseline: `08cf884729a8d1e4b99545643f33a60d35bae685`.

## Decision and acceptance boundary

The old rejection identified a real omitted adapter: a real coordinate on the full native solution carrier does not automatically give a real coordinate on an arbitrarily indexed subtype. The new source `ContinuationIndexOneTopology/Openness.lean` addresses exactly the existing **retained** index-one predicate. It does not assert local constancy of an arbitrary integer-valued index.

The implementation and its exhaustive Audit passed fresh compilation in run `48640393013/1` at source `5ec8e231f83b2a0805b6d8531187bd7ed7b39cff`, actual compiled merge `cbc16c22bf901587c5d80a5a005db05cdb2eaf25`. Independent review accepted the original strict receipts, all three complete required types, and all nine originating declarations, including five private declarations, with only the standard three recursive axioms. The independent receipt review has SHA-256 `78577b32a0ba5eb624ae3c861cfc2db198ea2344c2ad13a2884a0ee8ac3b2fbe`. See [the complete independent review](../proof-reduction-7cbd/continuation-topology-independent-receipt-review.md). This compiler acceptance concerns the three topology heads. The [final compactification deduction](../proof-reduction-7cbd/continuation-compactification-review.md) gives the full exact-input hypothesis map and preserves all surviving original analytic obligations.

No change is proposed to the fixed-K classification, index, extraction, energy, phase, inverse, correction, class-conservation, or coverage suppliers. The sole candidate retirement is `continuation-maps--one-dimensional-compactification`, by replacing it with its existing direct input `continuation-maps--breaking-coverage`; the full existing ancestry of that input must be preserved.

## 1. The exact native index-one interior

Use `ContinuationLocalFullness.NativeFibre`, the subspace of continuous maps of the full compactified square which arise from original native continuation strips at the SAME parameter. Use its existing `HasRetainedIndexOneMap` predicate, which carries:

- the original `RetainedNativeChart C` and represented state `x`;
- `(x,a) ∈ C.stateDomain`, `x ∈ C.tube.core`, and `C.tube.map x = m`;
- the original zero equation;
- Fredholmness and onto-ness of the actual fixed-state derivative at `x`;
- equality of that derivative's index with `C.stateLinearization.index`;
- that same actual index equal to one.

This is the existing physical-map version of `ContinuationClassLocalConstancy.Consumer.HasRetainedIndexOneWitness`, not a newly invented index. The index-one interior is its existing `IndexOneFibre` subtype. `NativeTopology.nativeStripMapHomeomorph` and `nativeStripSubfibreHomeomorph` identify it with the original native-strip carrier and original compactified-map topology; no new topology is selected for the interior.

### Exact openness argument

At a point with witness `(C,x)`, keep `C` fixed and set

`f(y) = C.sectionMap (y,a)`, `L = fderiv ℝ f x`.

The accepted `C.section_smooth` and openness of `C.tube.region` imply continuity of `fderiv ℝ f` near `x`. The already used theorem `L.IsFredholm.eventually_isFredholm_and_index_eq` gives Fredholmness and the SAME index in a neighborhood of `L`. Onto-ness is open by the identical quantitative right-inverse proof used in `Native/StripCenterRegularNeighborhood.lean`: choose the existing nonlinear right inverse of `L` and require `‖B-L‖ < ‖R‖⁻¹`. Pull back both operator neighborhoods along `fderiv f` and intersect with the ORIGINAL tube region.

The original fixed-parameter zero homeomorphism

`fixedParameterZeroHomeomorph C a : FixedRegionalZeros C a ≃ₜ FixedRegionalNative C a`

maps this open set of zeros onto an open native neighborhood. At each such zero `y`, `C.core_of_native` gives membership in the original smooth core. The existing original centre-index equality at `x` and the local equality `index Df(y) = index Df(x)` give equality with `C.stateLinearization.index`. Thus `(C,y)` is a witness of the SAME retained index-one predicate at each nearby physical map. The original chart, full endpoints, tracks and weight are unchanged.

Consequently the existing `exists_realCoordinate_of_retainedIndexOne` restricts through an open subtype inclusion to a real coordinate of the **entire original index-one interior**. This is precisely the missing `hloc` of `FaceCollars.exists_compactification`.

The new source implements this as `isOpen_hasRetainedIndexOneMap` and `indexOneFibre_locallyReal`. It does not use onto-ness to infer an index, compare independently chosen charts, or assume openness of the desired predicate.

## 2. All inputs to the existing collar assembly

Write `I` for that same original index-one interior and `F` for the two tagged full breaking carriers: an original index-zero K solution paired with an original isolated index-one autonomous orbit at either complete matching middle chord. Use `FaceCollars.exists_compactification` from `Unconditional/Gluing/CollarAssembly.lean`.

| Required input | Exact source or retained mathematical producer | Why no extra construction is hidden |
| --- | --- | --- |
| `Finite F` | The previously reviewed `continuation-maps--breaking-carrier-finite` direct deduction; full K index-zero compactness and isolation, finite full middle chords, and complete isolated autonomous fibres. All its original producers remain ancestors through sliced-inverse/phase-normalization. | `F` is exactly a finite sum of dependent sums of products. Empty and self fibres are included; no finite subset is selected. |
| `LindelofSpace I` | `NativeSelectedContinuationRegularityGlobal.nativeCarrier_secondCountable` uses `ContinuousMap.instSecondCountableTopology` for the compact square and original second-countable compact/cylindrical target. The same instance proof applies to the fixed parameter subtype, then the retained index-one subtype. | Second countability is hereditary to subspaces and implies Lindelöf. The new `indexOneFibre_secondCountable` only instantiates those existing instances. All nine targets are the original finite-dimensional product/submanifold targets. |
| Interior local real charts `hloc` | New same-C openness deduction above, followed by accepted `exists_realCoordinate_of_retainedIndexOne` and restriction through its open subtype. | This repairs the precise concern recorded in `proof-reduction-920f/conditional-applications-review.md`, rather than treating an arbitrary indexed subspace as open. |
| The same actual collars `κ` | Existing native recovery local-fullness/open-embedding theorem; the retained proper-ray/cofinal-tail construction and original corrections supply the original physical collar image. Reciprocal ray coordinates yield the `Ioo 0 ε` presentation required by `FaceCollars`. | These are coordinate presentations of the same original physical maps, with exact cofinal tails. The correction, inverse, phase, index and proper-ray producers remain required. |
| Interior convergence `hinl` | `ContinuationLimitUniqueness.Native.NativeConverges` defines the `.inl` case as `Tendsto (fun n ↦ (w n).map) ... v.map`; exact `nativeStripMapHomeomorph` and subfibre homeomorphism. | The original interior relation ALREADY is whole-square map convergence. No unproved upgrade from C0 convergence to jets is needed. |
| Boundary convergence `hinr` | The still Open `continuation-maps--breaking-coverage` is explicitly an iff for every old physical tail; exact proper-ray cofinal-tail equality transfers it to every selected collar tail. | Keep every-tail quantification and both signs. The native boundary relations retain their original unshifted K component, original autonomous orbit, all closed-strip jets and total physical energy. |
| Limit uniqueness `huniq` | `ContinuationLimitUniqueness.Native.native_limit_unique` and `Paper.admissibleFamily_native_limit_unique`. | These already handle all nine interior/negative/positive ordered cases. Restrict through the injective inclusion of the actual allowed index carriers. No new extraction or regularity premise is used. |
| A subsequential limit for every sequence `hseq` | The still-required full fixed-index energy, original ordered-level/bubble extraction, `index-one-level-control`, original class/index conservation and `index-one-broken-convergence`; `unbroken-limit-convergence` supplies the exact interior in the unbroken alternative. | These are existing Open ancestors and remain charged. Classifications identify the same extracted subsequence, middle chord, literal K level and autonomous orbit; no new selected limit or stronger compactness is assumed. |

The collar theorem then constructs a compact Hausdorff first-countable one-manifold on **that exact** `I ⊕ F`, with the original interior embedded openly and densely, boundary precisely `F`, and original interior/boundary sequential convergence. These are the target's full compactification clauses. Weight extension and actual count equations remain separate Open actions.

## 3. Source and current-status cautions

The new Lean source has one implementation origin and three public theorem heads. The manifest declares the existing compactification action, but it does not by itself claim its whole original contract formalized: the supplied boundary and extraction producers remain Open. The expected mathematical reduction is removal of a duplicated assembly task after all the above hypotheses are kept, not new unconditional proof of compactness today.

The source is now independently accepted, so the blueprint acquires no extra unfinished action named “index-one topology”. The full original-contract review also accepts the documented collar-theorem application. The original Open analytic inputs remain charged; this application does not assert unconditional compactness before those producers are completed.
