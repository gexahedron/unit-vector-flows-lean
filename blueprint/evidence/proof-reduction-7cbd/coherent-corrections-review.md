# Direct construction of the original coherent continuation corrections

Source basis: `08cf884729a8d1e4b99545643f33a60d35bae685`, 10 December 2026.
Candidate retirement: `continuation-maps--breaking-coherent-corrections`.
This is a proof-plan deduction from the unchanged original inputs, not a new
compiler acceptance of an all-paper adapter. No source or active metadata has
been edited by this review.

## The distinction from the unsuccessful 920f attempt

The excluded `ContinuationCoherentCorrections/Main.lean` constructor chooses
`continuousRetainedPaperFrames`. It cannot be used to replace an arbitrary
earlier retained selector. The deduction below does not use that constructor,
`AllPaperBreakingIndex`, or any excluded reader module. It applies the accepted
finite-dependent-family theorem to the literal original equations as supplied.
No equality of independently selected frame families is asserted.

The genuine input constructions remain the original sliced inverse, actual
equation continuity, physical phase, preglue residual, nonlinear remainder, and
finiteness of the actual allowed breaking carrier. None is proved by Newton.

## One index retaining every original object

Let B be the actual finite disjoint union of the allowed breaking carriers of
the required selected problems. The tags include the selected problem and
member, full outer and matched middle chords, sign, original central strip,
and the original autonomous representative. Its finiteness is the existing
finite-Sigma/Sum/Prod deduction from the original rigid full-fibre finiteness,
autonomous isolated quotient finiteness, and finite full chord carriers. It is
not a finite approximation of those carriers. The graph and chosen list of
required problems are finite; the nine constructors are the types of those
selected problems, not nine independently quantified infinite parameter sets.

For b in B take a threshold N_b beyond its retained frame start, phase start,
inverse threshold and residual threshold. Define P = Sigma b:B, Ici N_b.
For p=(b,R), use exactly:

| Accepted generic argument | Original value |
| --- | --- |
| `member p` | b, including its original problem/member/sign |
| `length p` | the original physical R |
| `E p` | original `StripW1p delta planes_(b,R) 4` |
| `F p` | original `StripLp 4` target for that same problem |
| `f p` | original retained `F_(b,R)` / `sectionMap` |
| `D p` | `fderiv Real F_(b,R) 0` |
| `Q p` | inclusion of `ker lambda_(b,R)` composed with the supplied sliced inverse |
| `region p` | original tube coordinate region |
| `rho b`, `C b` | positive original remainder radius and original remainder constant |
| `B b` | the original positive sliced inverse bound |
| `kappa b`, `A b` | the positive original residual rate and nonnegative residual constant |
| `start b` | N_b |

The weighted source is complete as the original closed completion. The
inclusion of the closed phase kernel preserves its norm, so `Q` has the
original bound and range exactly that kernel. Restricting the derivative to
the kernel and composing its supplied inverse gives `D.comp Q = id`. These
are identities for the original source and target; no change of norm or
target weight occurs.

The type families in `Finite.lean` are indexed by the entire parameter type
P. They do not require a fixed target manifold or a common Banach model across
B. Thus all eight compact constructors and `selectedMoving`, both signs, and
all original selected members use one invocation of the theorem. No geometric
identification between compact and moving models is required.

## Existence, common constants, and uniqueness

Apply
`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_finiteSliceCorrections`
in `JainFirst/Unconditional/ContinuationCoherentCorrections/Finite.lean`.
Every hypothesis is an exact clause of the retained preceding actions:

* `hregion` and `hquadratic`: `breaking-nonlinear-remainder`. Its current
  assumptions explicitly allow every supplied admissible frame family,
  including the same continuous family selected by the equation action.
* `hDQ` and `hQ`: `breaking-sliced-inverse`, composed with the isometric
  inclusion of its original kernel.
* `hresidual`: `breaking-preglue-error`; its accepted `paperResidualBounds`
  is for every supplied original retained frame family, rather than one
  particular selector.
* `Finite B`: the retained original finite-carrier deduction already required
  by sliced-inverse and its native compactness/isolation prerequisites.

The theorem takes a positive common minimum of the original radii and rates,
and common upper bounds before the member or neck. Its final threshold is
nonnegative; this is needed when weakening each exponential rate to the
common one. It selects one correction on the whole dependent parameter type
P, not a new correction each time a downstream consumer is used.

`FiniteSliceCorrections.correction_spec` gives the original region inclusion,
the actual original equation zero, membership in the original inverse range,
the exponential source-norm bound, the strict bound `norm x < r/2`, and
uniqueness among all original zeros in the same radius and inverse range.
The range identity above makes this precisely uniqueness on the original
one-phase slice. The `M`, `C0`, `r`, `kappa`, and `N` in the old action are the
record's `inverseBound`, `constant`, `radius`, `rate`, and `threshold`.

## Continuity of that same selected family

Fix b and a later base neck a, and take its original weighted source gauge G
from `breaking-equation-continuity`. The current conditional phase record
explicitly retains the exact original native/C1 certificate for this same
family, including its physical equation-jet background and offset. Preserve
that certificate and conditional record; a smaller informal statement of
continuity merely on an unspecified base-dependent ball is insufficient.

Use the existing original physical-phase output. Its functional is nonzero,
its kernel is the same slice, and its pullback through G is dual-norm
continuous on an open relative phase neighbourhood. Restrict to that
neighbourhood and the later closed neck ray. No inverse-family continuity is
needed and no inverse is reselected.

The theorem
`ContinuationCoherentCorrections.continuousAt_original_correction`
in `OriginalContinuity.lean` applies directly to the states already selected
above. It takes the same original `FramedSectionAt` family, the same gauge,
the original equation's native/C1 certificate, the original right inverses,
the phase, and the common Newton estimates. Its conclusion is continuity of
`G.sourceEquiv.symm x_(b,R)` at the original base neck.

The fixed-ball loophole is avoided by the accepted theorem
`continuousAt_gaugePulledSection_of_original_contract` in
`RegionalContinuity.lean`: from the same native/C1 background and offset it
proves joint equation continuity at every actual regional state. The chosen
state is regional by `correction_spec`; it need not fit a separately chosen
base-dependent source ball. The strict `r/2` bound supplies the interior
hypothesis of the moving-source zero-continuity theorem.

The weighted gauge's continuous norm reader and locally bounded inverse are
derived in `GaugeContinuity.continuousAt_sourceGauge_zero` from the exact
`ContinuousWeightedSourceGaugeFamily`; they are not extra producer demands.
The scalar phase case is already specialized in
`Continuity.continuousAt_carried_zero`. For a fully packaged proof,
`FramedFiniteContinuity.continuous_correctionAt` and
`PhaseFinite.exists_common_physicalPhase_continuity` express the same argument
for a heterogeneous retained frame family. The raw construction above avoids
the need to identify any alternative all-nine selected family.

Take a maximum of the finitely many original phase starts with the common
Newton threshold. `FiniteSliceCorrections.later_correction` or its framed
version `later_correctionAt` is a literal equality: increasing that threshold
retains the selected zeros and constants.

## Coverage of the original nine cases

The application uses no geometrical case-specific hypothesis beyond the
preceding exact section/phase/inverse/residual/remainder objects. In the compact
cases `.ordinary`, `.compactPhysical`, `.compactFinal`, `.ordinaryToIncoming`,
`.incomingToOrdinary`, `.selectedCompact`, `.ordinaryToSelectedIncoming`, and
`.selectedIncomingToOrdinary`, read the supplied negative or positive family
from its original `RetainedCompactBreakingFrames` value. For `.selectedMoving`,
read the negative or positive family from its original
`RetainedMovingBreakingFrames`. These are projections of the supplied value,
not calls to `retainedPaperFrames` or `continuousRetainedPaperFrames`.
The generic theorem treats the resulting original Banach source/target and
equation directly, so no additional readout, PDE, compactification, index,
class, or native-strip theorem is needed for this correction-state action.

## Blueprint substitution and remaining limits

Replace every use of the retired action by its unchanged original direct
inputs: `breaking-preglue-error`, `breaking-nonlinear-remainder`, and
`breaking-sliced-inverse`, preserving their transitive original equation,
phase and finite-carrier inputs. Select the family once where the proof
introduces it and pass that exact value to every later consumer. Do not
independently invoke choice inside separate downstream definitions.

The full actual geometry stays unfinished. In particular this gives no
recovered Fredholm index, labelled class addition, phase normalization,
native collar coverage, or constructed sliced inverse. It also does not
promote the Conditional phase action or establish its Open continuity
producer. The same proof choice is shared by all those later statements.

## Accepted-source provenance

The current source hashes are in `source-hashes.json` alongside this note.
The current GitHub acceptance record
`docs/validation/continuation-coherent-core-source-440d/hosted-success-48493913706/scoped-library-acceptance.json`
was read directly at the pinned baseline. It accepts the eleven implementation
origins and `CoreAudit440d` at source `534daa4cb0c2d53408b2973c7d3ee602b949f187`,
source head `38f9153fffc2ad1f5c39b376f2f6cd034ae5d32f`, producer run
48493913706 attempt 1 / job 148971334902. It records twelve fresh roots, 68
required public heads, eighteen definition bodies, four structures, and
recursive axioms restricted to `propext`, `Classical.choice`, `Quot.sound`.
Its explicit exclusion of the eight full-producer modules is respected.
This deduction relies only on the accepted generic roots and the exact
unchanged preceding construction contracts. It does not relabel the old
unaccepted all-paper producer as compiled.
