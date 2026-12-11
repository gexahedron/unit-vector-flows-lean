# External pregluing reuse and adapter audit

Date: 11 December 2026. Integration baseline:
`955a0083379ff33fa7b0405ab27ae731784b13f3`.

## Result

The additional retirement in this package is the construction-only action
`continuation-homotopies--composition-preglue`. Its proof uses sources
already accepted in this repository. No dependency upgrade, new analytic
estimate, selected-data replacement, or acceptance of a pending peer
implementation is required. The exact proof and fourteen source bindings
are in `composition-preglue-review.md` and
`composition-preglue-source-bindings.json`; the separate original-contract
review is `composition-preglue-independent-review.md`.

The external search also found useful newer pregluing estimates. Their
actual hypotheses do not discharge the retained weighted moving-family
error action, so this package does not retire that action.

## TauCeti: inspect the theorem, not just its name

The repository pins TauCeti at
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. The live upstream source inspected
on this date was
`fd2399a8accf3fb0547076009d73b86b887f43ff`:

- [Pinned Pregluing.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Floer/Pregluing.lean).
- [Inspected upstream Pregluing.lean](https://github.com/TauCetiProject/TauCeti/blob/fd2399a8accf3fb0547076009d73b86b887f43ff/TauCeti/Geometry/Symplectic/Floer/Pregluing.lean).

Both complete files were inspected, rather than assuming that live upstream
matches the pin. The upstream file contains additional theorems in
`TauCeti.SymplecticForm`:

| Theorem | Actual supplied hypotheses and conclusion |
| --- | --- |
| `exists_eventually_norm_floerOperator_preglue_le_of_eqOn` | A fixed finite-dimensional symplectic vector space, one autonomous Floer operator, a Hamiltonian chord, uniform exponential value and full first-derivative tail bounds, and exact equations on supplied exterior sets. It gives a pointwise exponential residual estimate where the translated exterior-set conditions hold. |
| `eLpNorm_indicator_floerOperator_preglue_le` | A bound on the central neck residual gives its unweighted `Lᵖ` bound over the strip for `1 ≤ p`. |
| `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero` | The components solve the same autonomous equation on the entire strip and have the stated exponential tails. It bounds the unweighted full-strip `Lᵖ` residual for every `1 ≤ p ≤ ∞`. |
| `exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero` | Under the same hypotheses, it also proves `MemLp` and the real-valued norm inequality. |

These are good ingredients for a future error implementation. They do not
identify the Euclidean splice with the native chart splice by themselves,
transport the physical residual through the actual chart and frame, or
compare its unweighted norm with the retained weighted physical `L⁴`
norm. The selected left and right comparison strips do not solve the same
autonomous equation throughout the transition windows. The relative
homotopy also adds its prescribed parameter perturbation on those windows.
Those distinctions are mathematical hypotheses, not API spelling changes.

The existing construction proof avoids these costs because it only needs
the literal map, smoothness, actual boundary membership and complete outer
faces. The current-main `StripGluingSmooth` theorems already accept precisely
the end convergence and component smoothness needed there.

## A quantitative limit that must remain explicit

The retained relative scale is `relativeScale(τ) = exp(-τ)` for `τ ≥ 1`.
The original error action explicitly retains this scale and the originally
selected positive weight `δ`. Its physical windows sit a distance of order
`τ` from the origin. With the stated weight `exp(δ |s|)`, a residual of size
`exp(-τ) ‖c*‖` on a fixed-width window yields a weighted contribution bounded
by a constant times

`exp(-(1-δ) τ) ‖c*‖`.

Consequently this estimate alone produces positive exponential decay only
after proving `δ < 1` for the retained selection (or an already supplied
stronger rate that dominates that weight). The recorded common-weight
contract states positive admissibility below the endpoint gaps; it does not
by that wording alone establish `δ < 1`. This audit neither changes `δ`
nor changes `relativeScale`, and makes no claim that such a change is a
permitted downstream re-selection. Any actual source proof of the required
retained bound should be attached explicitly to the error action. This
issue does not affect the construction-only retirement.

There is a direct source-supported way to impose the needed bound at the
paper's **initial** choice, before any regular member or solution chart is
selected. `ContinuationWeight.continuationCommonWeightCap` in
`JainFirst/Unconditional/ContinuationWeight/Main.lean` returns a positive
cap `β` and proves the full endpoint conclusion for every `0 < δ < β`.
Apply the existing local selector at `min β 1`. Its returned weight then
satisfies both the original cap and `δ < 1`. The quantified acceptance
predicate of `continuationCommonWeightOrder` is retained; equivalently it
can include this additional elementary upper bound.
`NativeCylindricalJointCapAssembly.exists_jointRetainedWeight` also accepts
an arbitrary positive external continuation cap and retains its complete
`Acceptance δ` predicate, so the same initial intersection passes through
the joint cylindrical selection. No spectral- or regularity-transfer
theorem is needed for an initial cap intersection. This justifies stating
the initial restriction in the paper. It does not show that an arbitrary
already supplied retained weight has the restriction, and does not close
the error action at its unchanged original quantifiers.

## Primary literature and other formal libraries

Salamon's [Lectures on Floer homology](https://people.math.ethz.ch/~salamon/PREPRINTS/floer.pdf),
especially the exponential-decay discussion and the gluing section, uses
the usual separation between an approximate glued map and the analytic
correction. The manuscript's terms "pregluing", "neck", "continuation
map" and "boundary condition" follow that convention. A simultaneous
smooth boundary chart is all that this construction uses; the proof does
not assert a simultaneous Darboux chart or a joint smooth extension at the
compactified infinite faces.

The local source checkout of Google's `formal-papers` project, revision
`7308d778fb017668cbed66cd6ebb2cd693f6d181`, was also inspected at
`PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean`. Its neck trapping and
removability results concern holomorphic-curve necks and do not supply
the actual varying-Hamiltonian, two-boundary, weighted native splice
attachment. The earlier energy-library incompatibility review remains
binding; no compact-surface energy result is substituted for a full strip
identity here.

## Existing implementation ownership and observed verification state

[PR 246](https://github.com/gexahedron/unit-vector-flows-lean/pull/246),
"Construct the original homotopy composition preglue", already owns the
specialized implementation. Its draft head inspected here is
`63059797f4d0c3bce619ba41c3ae927948f96889`. Its original-contract review and
the expanded application at
`d07d5c89c1fbaf5c796f7d0443dc8e4fffc725c4` cover the original full
composition carrier and the derivation of its finite fibres.

At inspection, [run 48587374105](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48587374105),
attempt 1, job `149297504649`, was **completed with conclusion failure**.
The API observation does not identify a mathematical mismatch or the
failed root. No successful contribution acceptance, fresh exhaustive audit,
or compilation of that application is claimed by this package. The peer's
source implementation and pending validation are preserved; no duplicate
Lean implementation is introduced. The retirement is independently
justified from the accepted current-main donors, with its remaining
original analytic prerequisites passed to every surviving consumer.
