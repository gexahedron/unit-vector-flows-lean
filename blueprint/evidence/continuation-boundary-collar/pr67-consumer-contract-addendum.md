# PR67: independent consumer contract addendum

This addendum accompanies `pr67-consumer-review-draft.json`. It reviews the exact relative-data source `32eb0c811b2ddaf3abd924318d4231ed5cc285e0` consumed by the boundary-collar lane. It neither claims `continuation-analysis--parameter-data` nor changes that action's status, statement or ownership.

## Original contract and required reconciliation

The original action row in `blueprint/atomic/catalogue.json` at commit `454fedf27fdda08ba57d67d98284b5f1ebbd8fa1` states:

> Construct one admissible family H_tau,c of smooth continuation homotopies whose finite boundary data are the already selected continuation maps.

The same row's assumptions additionally distinguish literal identity data, the original selected comparisons, every required neck length and their infinite-neck matched-building limits. They forbid endpoint replacement or independent reselection of the selected comparison maps.

The source implements the paper's inverse-homotopy route: the finite face at neck zero is the literal identity datum; the two original selected comparisons are recovered as the separated limits when the neck tends to infinity. It does not give a separate finite-neck face equal to each selected comparison. Consequently the original finite-boundary wording cannot be counted as literally proved without an explicit, archived reconciliation by the owning lane. This review preserves that qualification.

## Exact paper location

The relevant manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` at the same proof source `32eb0c811b2ddaf3abd924318d4231ed5cc285e0`, Git blob `e1397e219cebeb9e4ed99540e26163f06d63927b`.

Section 3.1, lines 1305–1316, uses

\[
\rho_T(s)=\eta(s+T)-\eta(s-T),\qquad T\geq 0.
\]

The boundary is stationary at zero neck and its two transitions separate as the neck grows. This is the identity-face versus broken-limit distinction formalized by the source. Lines 1317–1319 separately invoke finite cuts, endpoint convergence, fixed caps and adjoining a collar. Lines 1320 onward then discuss end-path straightening and relative index/Maslov comparison. Those later geometric and analytic steps are separate obligations.

No manuscript change is required to correct the neck-zero/infinite-neck distinction: this paragraph already states the appropriate model. The relative-data owner separately reserves the stale overview sentence about unperturbed moving comparisons.

## Same-data construction reviewed

For compact pairs, `selectedCompactRelativeData` preserves the two originally supplied selected continuation members. Its zero-neck datum is the original identity datum. The separated windows retain the corresponding selected members, including their whole almost complex structures and full endpoint data. Relative parameters decay at the separated limits; the local Hamiltonian derivatives converge uniformly on fixed compact coordinate sets.

For the prescribed moving comparisons, the actual construction consumed by our adapters is

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
```

Its two perturbation supports are the original translated comparison cores. The effective parameters are the originally supplied `bfirst` and `bsecond` plus the two components of `relativeScale T • c`; for each fixed candidate `c`, they approach those same selected parameters as `T → ∞`. The construction retains the whole original selected almost complex structure, full ordered endpoint chord paths, original compact factors, prescribed moving lower tracks and the original upper brane. It does not substitute the auxiliary central-only perturbation family.

The native confinement and free-region visit are proved for this actual translated family. The permitted direction-range and density results apply on these supports for positive necks. No uniform inverse multiplier near neck zero is asserted.

## Executable evidence and downstream scope

The separate consumer executable review passed for run `47782169343`, attempt 1, helper `477ada46fa84f923711f74135258ea852715062c`, artifact `16042669349`. It checked all 21 fresh strict roots, 126 new output parts, the immutable source/configuration/helper identities, 1,459 current project source/receipt bindings, the 26 changed-descendant source certificates and the exhaustive 20-origin audit: 538 declarations, including 175 private declarations and 260 required public heads, with only `Classical.choice`, `Quot.sound` and `propext`.

That artifact review reran no compiler. Inherited project output bytes and official external caches remain identified foundations; their authenticated bindings and replay records were reviewed. See the accompanying JSON for exact hashes.

Our `Relative` and `ActualArea` adapters consume precisely the literal translated datum, tracks and confinement within this reviewed construction. They do not need a separate finite-neck selected-comparison face. This is sufficient for the consumer scope while preserving the original-contract reconciliation and owning lane's acceptance decision.

Neither review proves matched solution-building convergence, completed-section Fredholmness or regularity, a selected relative parameter, compactification, global continuation energy, class/Maslov attachment or count identities. The collar's fixed outgoing reference also does not imply that its sewn band becomes the identity map at zero neck in both starting directions.
