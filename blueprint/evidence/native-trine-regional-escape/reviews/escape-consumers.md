# Independent review of regional compact-escape consumers

## Verdict and scope

**PASS — mathematical, original-object, source, and manuscript review.**
No defect was found in the three reviewed consumer modules. This is a source
review, not compiler acceptance. Strict compilation and the exhaustive
actual-origin recursive axiom audit remain separate required evidence.

Reviewer: `/root/frontier_review`, 6 December 2026. The reviewer did not author
any of the three modules reviewed here. The reviewer did author the upstream
`NativeTrineRegionalSeparation.lean`; its proof is therefore expressly outside
this independent-review scope. Its exported two-separation conclusion was
checked for correct use by the consumers, not independently certified here.

## Exact reviewed sources

All paths below are relative to the repository root.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeTrineRegionalEscape.lean` | `8fef1a50e0c7e308f734199dc5fbcc75f64e695ae67913bc4b6f2fd81ff12955` |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeFinite.lean` | `f91afa92d69f244d54973252a8444056bdb2f151ca1fd126cb272eec59e00d6f` |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeSelected.lean` | `83b8e1a2afb104263fb50b890b44d2616da181b1befa8167fb6138b67567f53f` |

Supporting sources inspected to establish the exact consumer contracts:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeBaseStageOriginalPacket.lean` | `674fe0ad85658ab8b12b67d7693b9e03aed41072aada08c3867ae1c08f5c4247` |
| `JainFirst/Pairwise/TrineHeightGluingFiniteFamily.lean` | `47def6b6c34e936d629dfe1e30793c221e26501d8c2025519b252ae96b7c2c63` |
| `JainFirst/Pairwise/NativeTrineRegionalFamilyFinite.lean` | `bb01e4bcd4c6d27c72607183e40007b90dd216d254f0d614b672642f822e85fd` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453` |

The definitions and proofs of `prescribedHeightChordEquiv` in
`TrineHeightChords.lean` and
`exists_open_stripModuli_avoiding_two_separations` in
`TrineSpatialGluingPropernessQuotient.lean` were also inspected.

## Original native objects and topology

The first module uses `StripModuli input output` and the literal native
projection `stripPoint D input output`. It never substitutes a completed-zero
quotient or a selected finite set of quotient points.

The geometric input is the two positive separations of the same original
regional zero at positions shifted by `-ℓ` and `+ℓ`. For each original
unbroken quotient point, the existing open-quotient-neighborhood theorem
produces an open neighborhood avoiding every sufficiently long configuration
with those separations. The supplied native recovery is used only through
the full compactified-map equality `g.map = C.physicalMap`.

Both exterior chords remain the original complete Hamiltonian paths in the
dependent type `Strip D input output`. The exact native recovery corollary
uses `C.nativeStrip hδ`, whose full compactified map is definitionally
`C.physicalMap`. No endpoint-value-only replacement or alternate recovery is
introduced.

The finite-subcover proof is valid for an arbitrary compact subset of this
original quotient and does not require the quotient to be Hausdorff. The
separate nonconvergence theorem correctly uses the constructed open
neighborhoods directly, with `[p.NeBot]`, rather than inferring it from
cocompact convergence under an unstated separation axiom.

The branchwise statements keep the intended order of quantifiers: fixed
component witnesses and a threshold precede every regional zero satisfying
the common decaying norm bound. The threshold may depend on the prescribed
compact set. No uniformity over all compact subsets at once is asserted.

## Complete carrier and common threshold

`TrineHeightBrokenConfigurations D` is the complete dependent sum over input
chord, output chord, middle chord, and the two isolated component points. Its
definition introduces neither an energy cutoff nor a chosen finite
subcarrier.

`TrineRegionalFamilyData.eventually_recovery_outside_compacts` uses the
existing `Finite` instance only to combine all branchwise eventual
statements. It applies the result to exactly `A.zeros b ℓ hℓ`, with its own
recorded `A.norm_le b ℓ hℓ`. The datum, branch, weight, state, and physical map
are unchanged.

The explicit-threshold theorem
`TrineRegionalFamilyData.exists_neck_quotient_outside_compacts` retains the
supplied original nonstationarity threshold `N`, proof `hN`, and witnesses
`hNonstationary`. Its new threshold is `max N T`; its conclusion uses the
same `A.quotient` and the supplied nonstationarity witness restricted to the
later ray. It makes no new choice of zero, strip, branch, datum, or weight.

The resulting expressions contain differently associated compositions of
inequality proofs. These are proofs of the same proposition, so proof
irrelevance identifies them; this does not assert equality of independently
selected mathematical witnesses.

The self-contained corollary first obtains the already proved common
nonstationarity threshold of the same `A`, then intersects it with the escape
threshold and the caller's requested `N₀`. Only this corollary supplies its
own nonstationarity witnesses. The explicit-threshold theorem remains
available for the exact broad action, which must keep previously supplied
ones.

## Original selected packet attachment

The two selected-data theorems use the original `F`, parameter `a`, weight
`δ`, rate, and `hPacket : OriginalLocalPacket ... F a`. They do not invoke
another selector.

The destructuring pattern

```lean
obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hPacket
```

was checked against the actual packet definition. The six skipped fields are
the end-gap witness, pair regularity, parity, off-center regularity, isolated
regularity, and finite-chain index additivity. The next field is exactly

```lean
∀ input output : HamiltonianChord (F.data a) globalTrine globalEquators,
  Finite (IsolatedStrip input output)
```

It is the full original global-label isolated-fibre finiteness statement,
not the later native-label field or a restricted chord-pair claim.

`prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ` is an equivalence
from `Bool × Bool` onto the entire actual Hamiltonian-chord type. Its
construction uses the full-path four-chord classification. Thus
`Finite.of_equiv` and `trineHeightBrokenConfigurations_finite hFinite`
correctly discharge finiteness of the entire original broken carrier.

The regional family remains `A : TrineRegionalFamilyData (F.data a) δ`
throughout. The strict positivity premise `hδ` is explicit where actual
finite-energy native recovery is constructed. The more general exact-map
recovery results need only the nonnegative weight premise they state.

## Relationship to the blueprint action

The reviewed results supply the missing compact-escape consequence for every
supplied original regional-zero family with a common norm envelope tending
to zero, including an explicit attachment to the same original selected
local packet. This removes the old inverse-bound restriction without
assuming compact escape, an energy identity, a class identity, regularity,
index information, neck continuity, or a collar.

They do **not** construct the coherent family `C` of
`strip-gluing--trine-coherent-corrections`. They also do not identify an
arbitrary supplied `A` with that still-missing original coherent family.
Consequently `collar-coverage--trine-coherent-compact-escape` must remain
Open until the exact coherent producer is available and the universal
consequence is applied to its same zeros and original selected packet.

Once that producer exists, its common `2*M*K*exp(-rate*ℓ)` bound gives the
required decaying envelope. The explicit-threshold consumer can then retain
the original nonstationarity threshold and witnesses. No conclusion of
properness, injectivity, local fullness, or collar coverage follows merely
from the present escape theorem.

## Manuscript correspondence

The reviewed manuscript gives strip maps the compact-open topology on the
compactified square and works with the original longitudinal translation
quotients. Its local phase discussion explicitly uses uniform control on
that square to exclude large translates. The reviewed escape argument uses
those same objects and topology, with two separated component windows.

The manuscript invokes the usual broken-strip ends in its finite boundary
calculation. This contribution supplies one necessary analytic consequence
for that construction; it does not purport to prove the whole boundary
classification or gluing statement. No manuscript correction is required
for this scoped result.

## Limit of this acceptance

The reviewed three files contain no `sorry`, `admit`, or new axiom. No
compiler, optional test, or axiom-audit command was run by this reviewer.
This report accepts the mathematical/source contracts at the exact hashes
above, subject to independent strict Lean execution and recursive axiom
acceptance. If a reviewed source changes, the affected portion requires a
fresh review.
