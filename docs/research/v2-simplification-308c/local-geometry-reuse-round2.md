# Second audit of the remaining local geometry

Reviewed on 9 December 2026 against the manuscript published at
`bb021c49785c5666027b1675ad60deb9ff882394`, and the source after the merge of
main `14389c1bebb71335e2ad8bbecb51409c475c9fc8` into the simplification branch
(`4c946db7db833aecf6914da28633f1c799c52c96`). This is a source and mathematical
review. It does not report a new Lean build or promote any blueprint record.
The subsequent attaching-node audit in Section 10 identifies one proposed
adapter that can be supplied by existing exact native constructions; its
additive specialization and exhaustive audit are awaiting compilation.

## Result and cost accounting

The audit did **not** find a justified way to delete the last local
index-two disc-boundary identity. Several attractive alternatives would
replace it by a larger analytic construction, or assume its conclusion.
They should not be added as required work in the reduced route.

The useful restriction remains the original local triangle datum and one
same-ended index-two moduli space, from `M+` to `M+`. Existing native results
already reduce its concentration alternative to one minimal disc attached
to a stationary strip. They also classify the round triangle discs more
strongly than the paper requires. Those are existing proofs to consume,
not newly completed actions.

This review adds **zero required Open actions** and claims **zero newly
retired Open actions**. In particular, a smaller collection of geometric
examples, a new name for a boundary identity, or a reference to an
unformalized Floer theorem is not counted as saved formalization work.

## 1. Why the remaining diagonal identity contains real information

After the established grading and antipodal cancellation, the four-generator
operator has the form

\[
D M_+=s_2M_-,\qquad D M_-=s_4M_+,\qquad
D m_+=s_1m_-,\qquad D m_-=s_3m_+.
\]

The factor swap and reversal relate the four coefficients by units and a
coefficient involution. They do not alone force any coefficient to vanish.
For example, take all four coefficients to be `1`, all comparison units to
be `1`, and let the coefficient involution act in its usual way on the
scalars. This operator obeys those algebraic symmetry relations but has
`D² = id`. Its kernel is zero, so it also satisfies the weak primitive
condition `ker D ⊆ im D`. Thus deleting the diagonal relation requires some
new geometric information, not a further manipulation of these symmetry
relations.

The relation used in the paper supplies precisely that information:

\[
[M_+]D^2M_+=s_4s_2=m_0(L)+m_0(T)=0.
\]

Over the domain used in the universal calculation, the swap relation then
forces `s₂ = s₄ = 0`, and reversal gives the remaining two zeros. Taking a
trace instead does not help: on either two-generator block the two diagonal
entries agree, so their sum is automatically zero in characteristic two.
Likewise the off-diagonal entries of `D²` are already zero from the displayed
block form. Their bubble-free boundary identities give no replacement for
the one diagonal relation.

Calling `m₀(L)=m₀(T)=0` weak unobstructedness does not bridge this gap. One
still needs the geometric theorem identifying the square of the *actual*
strip-count operator with those disc counts. A theorem whose definition
already includes that identity merely moves the obligation.

## 2. Native results that already remove unnecessary generality

The following facts are present in the checked source architecture. Their
interfaces retain actual strips, marked discs, endpoint labels, and the
chosen weight. They are substantially stronger than a hypothetical count
identity on an unrelated abstract complex.

| Source | Existing result | What it does not supply |
|---|---|---|
| `JainFirst/Pairwise/TrineHeightCriticalEnergyCompactness.lean` | `exists_trineHeight_family_uniform_indexTwo_concentration_alternative`: an actual fixed-ended index-two sequence either has one or two smooth broken levels, or one stationary profile with exactly one boundary concentration point; the latter forces equal ends and source energy `2π` | A smoothing of the disc node, or an exhaustive collar around it |
| `JainFirst/Pairwise/TrineHeightCriticalEnergyCompactnessDisc.lean` | `TrineHeightCriticalBoundaryProfile.exists_physicalFirstDisc`: the concentration constructs an actual nonconstant disc of area `2π`; the original sequence, rescalings, jets, and mass footprint are retained | A homeomorphism from a gluing interval onto all nearby native strips |
| `JainFirst/Pairwise/TrineHeightDiagonalIndexEnergy.lean` | `exists_trineHeight_family_uniform_diagonal_indexTwo_energy`: an actual same-ended index-two strip has energy exactly `2π` | Energy strictly below the disc threshold |
| `JainFirst/Pairwise/TrineHeightLowEnergyProfiles.lean` | `exists_prescribedHeight_lowEnergy_profile_chain`: below `2π`, actual selected profile chains have no concentration, retain endpoint matching, energy, and signed relative class | A low-energy bound for the critical diagonal family |
| `JainFirst/Native/TrineDiscEvaluationHomeomorph.lean` | `triangleClassEvaluationHomeomorph`: for each of the three exact diagonal classes, the round one-marked disc quotient is homeomorphic to the triangle by boundary evaluation | A strip-to-disc gluing correspondence |
| `JainFirst/Unconditional/DiscRightInverse/TrineDisc.lean` | `nonempty_trineFaceChart`: every actual local disc face has a chart with the literal endpoint and evaluation reading; the disc operator is surjective, and evaluation is an isomorphism on its kernel | An inverse for the glued strip operator in a specified degenerating norm |
| `JainFirst/Unconditional/DiscRightInverse/TrineNodal.lean` | `nonempty_trineNodalFaceInverse` and `matched_bijective`: the actual node-matched disc/strip linear problem is invertible | Uniform comparison between that nodal problem and a chosen positive-scale strip realization |

In particular, replacing the paper's unknown common triangle count `n` by
an explicit classification of three discs would not remove new work: that
classification is already available. It could simplify exposition in a
different presentation, but the remaining analytic interface is between
the nodal discs and the positive-scale strips.

## 3. Forward gluing is not enough for boundary parity

A forward gluing map constructs a branch approaching a prescribed nodal
configuration. The diagonal identity needs the parity of **all** branches
that approach that configuration. These are different conclusions.

A simple topological model shows the issue. Start with a closed interval
and declare its midpoint to be a proposed bubble face. Remove the midpoint
and the two ordinary endpoints to obtain the regular one-dimensional
pieces. There is a forward half-interval approaching the proposed bubble
face from the right, and every convergent sequence has one of the three
declared limit points. Nevertheless the midpoint has two incident branches.
Counting it once as a boundary point produces the wrong mod-two boundary
count. Finite lists of limiting configurations and a forward branch at each
configuration do not rule this out.

Consequently one cannot simply retire the disc coverage, normalization,
or converse-estimate actions while retaining only the forward Newton
correction. The full collar theorem could, in principle, be replaced by a
weaker theorem saying that the local mod-two degree at each disc face is
one. Such a theorem would still have to account for every nearby native
strip and prove that any additional branches contribute an even number.
No compatible formalized theorem supplying this was found in the audited
sources. It is not currently a proved saving.

The same warning applies to symmetry cancellation at disc faces. Equality
of the three round disc counts does not automatically imply equality of
the end multiplicities of a perturbed strip moduli space. An equivariant
identification of those actual ends, including finiteness, would be needed.
The first-height perturbation does not have the full cyclic symmetry that
permutes the three disc classes.

## 4. Clean-strip doubling: a real idea with an expensive missing bridge

Let `r` be reflection in the equatorial plane on every sphere. With the
round product complex structure, `r` is antiholomorphic, its fixed locus
is `T = E³`, and `r(L)=L` because it acts by the same orthogonal map on all
three vectors. An unperturbed holomorphic strip on `(L,T)` can therefore be
Schwarz-reflected across its `T` boundary. The reflected strip has both
boundary arcs on `L`; after the appropriate finite-energy removable-end
argument it is a disc with boundary on `L`. This explains why explicit axial
discs are a plausible source for a computation in a clean-intersection model.

However, the actual four-generator datum uses

\[
H_\varepsilon(u)=\varepsilon(u_1)_x,\qquad 0<\varepsilon<\pi.
\]

Its time-one flow `φ` rotates only the first sphere. Removing the Hamiltonian
by `v(s,t)=φ_t⁻¹u(s,t)` leaves the lower boundary on `L` and changes the upper
one to `Tε=φ⁻¹(T)`. Since this rotation is holomorphic, the round structure
itself causes no difficulty. The difficulty is the boundary reflection:

\[
r_\varepsilon=\varphi^{-1}r\varphi=\varphi^{-2}r,
\qquad r_\varepsilon(L)=\varphi^{-2}(L).
\]

For `0<ε<π`, the last Lagrangian is different from `L`: rotating only the
first vector in an ordered equilateral triangle does not in general
preserve the vector sum. Thus the doubled object has boundary on two
different Lagrangians, and the classification of discs with boundary on
`L` does not apply. In the original gauge, reflection extends the
Hamiltonian equation, but does not turn it into the round disc problem.

Taking `ε=0` or `ε=π` restores this particular reflection property but also
restores the clean circles. The native theorem
`prescribedHeightChord_nondegenerate` in
`JainFirst/Pairwise/TrineHeightChords.lean` explicitly requires `0<ε<π`;
its proof uses the nonvanishing of `sin ε`. The four isolated chords cannot
be kept by setting the height to either degenerate value.

There is a useful broader obstruction to this attempt. Suppose three
orthogonal maps `A₁,A₂,A₃` act factorwise and preserve the ordered triangle
Lagrangian. For every unit vector `u` and every unit `v⊥u`, apply the
triangle equation to

\[
u_1=u,\quad u_2=-u/2+(\sqrt3/2)v,\quad
u_3=-u/2-(\sqrt3/2)v.
\]

Subtracting the equations for `v` and `−v` gives `(A₂−A₃)v=0`. Varying `u`
shows `A₂=A₃`; substituting back gives `A₁=A₂`. Hence factorwise reflections
preserve `L` only when all three reflections agree. Their fixed product
torus then comes from one common equator, whose intersection with `L`
again consists of the same two clean circles. A different tilt of the
three factor equators does not repair the problem.

A clean-intersection calculation would therefore require one of the
following genuinely new comparisons: a Morse–Bott cascade-to-strip
correspondence as `ε→0`, or a mixed comparison between a clean model and
the current nondegenerate strip operator. Such comparisons have
non-isolated asymptotic manifolds, zero asymptotic modes, gradient segments,
and their own gluing and coverage problems.

The repository names that might suggest this bridge do not provide it:

- `JainFirst/Unconditional/PSS/CyclicTrineStrips.lean` defines
  `CyclicTrineStrips` by requiring the dual-number square identity and the
  leading-count comparison, and then proves the algebraic consequence.
- `JainFirst/Unconditional/PSS/MixedTrineStrips.lean` similarly includes
  the mixed boundary identity and exact-local leading coefficients among
  the hypotheses of `MixedTrineStrips`. Its own documentation identifies
  those as outstanding geometric comparisons.
- The existing scalar reflection and half-strip reflection modules are
  local analytic tools. They are not a clean-intersection Floer comparison.

There is also a classical hypothesis mismatch. Schmäschke's
[Floer homology of Lagrangians in clean intersection](https://arxiv.org/abs/1606.05327),
Introduction, condition `(M)` and Theorem 1.1, assumes a pair Maslov period
`N≥3`. The present triangle/equator pair has Maslov-two disc classes. The
paper's theorem cannot be cited unchanged to bypass their bubbling, even
before formalization and coefficient adapters are considered. Its Sections
7.3–7.6 also explicitly include the uniform inverse, quadratic estimate,
continuity and surjectivity parts of gluing; the missing work has not
disappeared in that model.

## 5. Symmetry and energy shortcuts that remain invalid

The involution consisting of a diagonal half-turn about the height axis
followed by swapping factors two and three is not free on the ambient
target. Its fixed locus has two sphere components: the first vector lies
on one of the two axis points and the other two are related by the
half-turn. Intersecting with the triangle boundary gives circles, while
the torus boundary gives great-circle conditions. Nonconstant strips in
this fixed locus are possible. Consequently cancellation cannot be
deduced by asserting that all nonstationary strips occur in free pairs.
The coefficient permutation is an additional issue: a pair of strips
related by the factor swap need not have equal weights.

Energy exclusion is decisive below the first disc area, and the native
low-energy theorem already exploits it. It cannot remove the required
diagonal face, because

\[
E(u)=\pi\operatorname{ind}D_u=2\pi
\]

for the same-ended index-two family, whereas a minimal disc has area
`2π`. Shrinking `ε` does not change this equality. The budget permits one
disc and a zero-energy stationary principal strip exactly.

Nor does a uniform bound on continuation curvature mean that the energy
is below `2π`. The actual continuation identity also contains area and
Hamiltonian endpoint terms. The source theorems
`exists_compactRoundTrip_curvature_cost_bound` and
`exists_translatedData_curvature_cost_bound`, in the compact and moving
relative-continuation curvature files, supply a finite common allowance;
they do not assert an arbitrarily small allowance. Longitudinally
stretching a transition decreases its derivative but increases its
support, so the integrated curvature cost does not automatically shrink.
Any global replacement by low-energy compactness needs a quantitative
bound for the actual chosen data, including the planar geometric area.

## 6. Literature that applies to the actual triangle

The relevant triangle is the ordered configuration in `(CP¹)³`,
homeomorphic to `SO(3)≅RP³`. It is not the Chiang Lagrangian of unordered
triangles in `CP³`.

Jack Smith's
[Discrete and continuous symmetries in monotone Floer theory](https://arxiv.org/abs/1703.05343)
treats the family `L=PSU(N−1)⊂(CP^{N−2})^N`; the present triangle is the
case `N=3`. Proposition 5.2.2 classifies the relevant axial discs, and
Lemma 5.3.1 identifies their classes. These support the geometric
conventions and match ingredients already formalized in this repository.
They do not compute the current perturbed triangle–torus strip operator.
Theorem 5.8.2 proves self-nondisplaceability using a suitable B-field over
`ℂ`. Its coefficients and invariant differ from the weighted
characteristic-two pair calculation used here.

Smith's
[A monotone Lagrangian casebook](https://arxiv.org/abs/1905.04005),
Sections 6.2 and 7.2, also concerns exactly this `SO(3)` Lagrangian. The
self-Floer wideness cases in Theorem 6.4 are characteristic three or five,
depending on the relative spin structure. They are not the current
weighted characteristic-two statement. Section 7.2 shows that composing
the triangle correspondence with an equator produces the monotone
Chekanov torus in `(CP¹)²`. This is a genuine geometric reduction in
dimension, but transferring strip counts through it uses
Wehrheim–Woodward quilt composition. The additional shrinking-seam
compactness/gluing, weights, and comparison of actual complexes were not
found formalized. The dimension reduction is therefore not a demonstrated
reduction in remaining work.

Evans–Lekili's
[Floer cohomology of the Chiang Lagrangian](https://arxiv.org/abs/1401.4073),
Lemma 3.3.1, remains useful for the general homogeneous-disc regularity
argument. Its characteristic-five computation for the Chiang Lagrangian
does not identify the ordered triangle–torus Floer group.

## 7. Additional GitHub candidates checked

The searches in this round extended the previously recorded audit of
`t4v1/damian_formalizare`, `FormalCommons/symplectic-geometry`,
`google-deepmind/formal-papers`, and the already reused Tau Ceti boundary
parity. The following new candidates were inspected at native source level.

| Repository and pin | Evidence inspected | Suitability and adapter cost |
|---|---|---|
| [`bwuebben/donaldson-atiyah-floer`](https://github.com/bwuebben/donaldson-atiyah-floer/tree/f691135514c97fa36fe8f72faab7f0d9fa5497fd) | Complete recursive tree at `f691135514c97fa36fe8f72faab7f0d9fa5497fd`; no `.lean` files | Manuscripts discuss sophisticated mixed-equation gluing, but there is no Lean producer to import. Gauge-theoretic hypotheses and matching problems differ from the local disc/constant-strip node. |
| [`s-kav/s2-flow-research`](https://github.com/s-kav/s2-flow-research/tree/341056810b083de3410a8205bd0eccc0c8170370) | Complete recursive tree; `FORMAL_STATUS.md`; `src/s2flow/proof/theory/gram_compression.py`; no `.lean` files | The stated scope is two named infinite snark families, with the universal conjecture explicitly left open. The Gram code verifies a supplied rank-three PSD certificate with numerical tolerances; it does not produce such certificates for every bridgeless graph. It cannot replace the universal existence theorem or the local Floer calculation. |
| [`TauCetiProject/TauCetiRoadmap`](https://github.com/TauCetiProject/TauCetiRoadmap/tree/570d1904d17e19622d515794931c83160aaf1b0e) | Recursive tree and Heegaard Floer roadmap | `Suggested.lean` files and roadmaps are proposed interfaces, not proof producers. The roadmap explicitly assigns holomorphic compactness, gluing and Floer comparisons to the analytic development. It is not evidence that a compatible gluing theorem has landed in the code repository. |

No new dependency is recommended from these repositories. The search did
not establish a universal absence claim about all external Lean code; it
established that these concrete candidates do not discharge the requested
local theorem.

## 8. Norms: a bounded inverse is a sufficient mechanism, not the conclusion

The native theorem
`ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face` in
`JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean`
rules out a uniform inverse bound in the specified ordinary measured
realization. It does not prove non-surjectivity, and its statement should
not be silently extended to a different local realization. Nor does its
lower obstruction give an upper estimate for the growth of inverse norms.

One possible implementation direction is to estimate the preconditioned
Newton remainder directly. If `Qε` is the same chosen right inverse and
`Dε` the derivative, it suffices for contraction to control

\[
\|Q_\varepsilon[(F_\varepsilon(x)-D_\varepsilon x)
 -(F_\varepsilon(y)-D_\varepsilon y)]\|
 \le q\|x-y\|,\qquad q<1,
\]

together with the preconditioned initial defect and the actual slice.
A separate uniform bound on `‖Qε‖` is stronger than this condition.
For example `Fε(x)=ε(x+x²−ε)` has inverse derivative `1/ε` at zero,
while its preconditioned Newton map is `x↦ε−x²` and has uniform contraction
estimates on a fixed sufficiently small interval.

This observation is not a proposed proof of the geometric estimates. The
native `ParametricNewton.lean` and imported `PaperLib/NewtonResidual.lean`
already expose the Picard map and residual estimates, so there is little
abstract fixed-point theory to gain from a further external import. The
substantial open work remains to prove the required estimates for the
actual local glued equation and to capture every nearby native solution.
Changing only the norm notation or omitting the converse does not do that.

## 9. Terminology and presentation consequences

The next paper revision should keep the proof's actual scope clear:

- Introduce `L` as the **ordered equilateral-triangle Lagrangian** in
  `(CP¹)³`. Cite Smith for this exact example when using its axial discs;
  distinguish the Chiang example whenever citing Evans–Lekili.
- Call the operator a **strip-count operator** until a square-zero
  statement has been established. An intertwining identity for two such
  operators is not automatically a chain map between complexes.
- Present `ker d ⊆ im d` explicitly as the condition that every vector
  killed by `d` has a primitive. Calling it acyclicity without `d²=0`
  would suggest an unavailable homology quotient.
- Describe the last local analytic input as the **boundary identity for
  the same-ended index-two strip moduli space**. “One identity” does not
  mean “one easy formalization action”; its gluing and exhaustive-end
  requirements remain substantial.
- Use **weighted Maslov-two disc count** on first introduction of the
  scalar `m₀`, with “disc potential” as the conventional shorter name.
- Keep the distinction among Fredholm index, dimension after quotienting
  translation, and dimension after adding a homotopy parameter.

The accounting should explain separately which geometric constructions
have disappeared, which previously proved tools are reused, and which
remaining statements have only been narrowed. This is the clearest way to
answer why a route with more Open records was not yet demonstrated to
require less work.

## 10. The stationary attaching-node normalization is an existing exact construction

The migration proposal includes the new action
`local-diagonal--stationary-node-normalization`. Its precise requirement is
to move the attachment of a minimal disc at the stationary chord to strip
length zero, in the same native quotient and with the original labelled
class and coefficient. This requirement does **not** need another analytic
theorem. The source already supplies the operations and equalities on the
relevant actual carriers.

The additive module
`JainFirst/Pairwise/NativeStationaryDiscNodeNormalization.lean` specializes
these operations. Its companion `NativeStationaryDiscNodeNormalizationAudit.lean`
checks every declaration owned by the module, verifies the nine required
public theorem heads and their original owner, and recursively permits only
`propext`, `Classical.choice`, and `Quot.sound`. At the time this section was
written, the new module and audit had not yet been compiled. They therefore
justify a concrete, small implementation candidate, not an already recorded
successful build or promotion. The final two-root import closure contains
1,517 inherited project modules; 54 are missing from the currently qualified
dependency index. These are cache-availability counts, not additional
mathematical tasks.

### Physical map, native strip, and coefficient

`DiscClassSurgery/Uniform.lean::compactifiedMap_lengthShift` proves the
literal identity

\[
 \operatorname{preglue}_{a,\varepsilon}(s+a,t)
 =\operatorname{preglue}_{0,\varepsilon}(s,t).
\]

The same `AttachedDisc` is used on both sides, so its physical disc, mark,
boundary label and scale are retained. The additive theorem
`stationaryPreglue_translate_to_node_zero` states this equality for the
actual continuous maps on the compact square. The existing pointwise
closeness theorem also transfers the same radius to zero; its specialization
is `stationaryPreglue_closeness_to_node_zero`.

The genuine longitudinal translate of an actual Floer strip is already
constructed by `Strip.longitudinalShift`. It has the same equation, both
asymptotic chords and both labelled boundaries. For nonstationary strips,
`StripShiftQuotientTopology.lean::stripPoint_shiftNativeStrip` proves equality
in the existing native translation quotient. The polygon-class translation
theorem and `NativeCoefficientModuli.lean::nativeStripWeight_translation`
prove the original class and coefficient are unchanged. The new
specializations include both the native-label carrier and the original
`globalTrine`/`globalEquators` carrier, using the existing `nativeLabelStrip`
conversion explicitly.

The retained critical configuration is covered by applying the universal
identity to `trineAttachedDisc C` and using the existing `trineAttachedDisc_*`
facts. This keeps the retained physical disc `C.disc`, mark `1`, and the class
indexed by `C.class_index`. It does not replace that disc with a fresh quotient
representative. The optional named wrapper
`trineCriticalPreglue_normalize_node` and its expanded audit are archived in
`source-proposals/`, rather than imported by the active roots: the wrapper
would add no mathematical content and would bring in unrelated retained
critical-configuration applications.

For the same reason, the active module reproduces only the elementary
node-zero coordinate calculation from `compactifiedMap_lengthShift`, with
source attribution, instead of importing the whole `DiscClassSurgery.Uniform`
application. The actual `DiscFaceBuildings.Face` carrier remains in scope.
This reduces the inherited dependency shortfall from 211 to 54 while retaining
the complete normalization contract. It does not manufacture a new proof of
the coordinate identity.

### The marked building and the rooted-carrier issue

The published building equivalence fixes its root. Therefore arbitrary
rerooting cannot be used to justify node normalization; the issue identified
in PR 172 remains separate.

The needed two-component carrier has a direct proof that respects this
restriction. In
`DiscFaceBuildings/Independence.lean::discFaceData_reparametrizes`, the
vertex permutation is literally `Equiv.refl`. Its root is the filled
stationary strip, its other component is the attached disc, and only the
root flag changes. The proof uses a literal strip translation on the root,
checks the perturbed equation, the two end flags, boundary labels, node
matching, energy and class, and extends the chosen disc automorphism to the
sphere.

The new specialization
`stationaryFace_normalizeNode_reparametrizes` passes
`DiscAutomorphism.refl` and the **same** `FaceRep f` on both sides. The target
root flag is `referenceFlag (faceUpper f)`, defined in the source as the
canonical strip chart at length `0` and the original boundary side. The
disc map, marked point `1`, original relative class and disc label are
literally unchanged. The already proved `faceData_valid` supplies validity
at both flags. The result gives one generating step of the existing rooted
building relation, and
`stationaryFace_normalizeNode_same_building` gives the corresponding quotient
equality. `stationaryFace_normalizeNode_same_disc_component` records literal
equality of the labelled disc components as an additional guard against
accidental representative replacement.

The structural `DiscFaceInputs` hypotheses used here are also already
constructed for the retained family by
`DiscFaceBuildings/Main.lean::trine_inputs`: the actual unary marked strip
data, closed labels, the prescribed round boundary structures, and the
zero-class Maslov calculation. They are not new geometric inputs of the
specialization.

This is a theorem for the actual stationary-strip-plus-disc face carrier.
It does not assert that every arbitrary rooted building can be converted
to that carrier. Such extraction, if requested elsewhere, must use its own
valid proof and cannot be inferred from this normalization theorem.

### Workload consequence and limits

After the additive module and exhaustive audit pass, the node-normalization
record should be removed from **new Open work** and cited as existing native
transport with a checked consumer specialization. No replacement Open
action is needed for it. This saves one proposed adapter; it does not delete
the remaining local disc gluing or its exhaustive-end requirement.

The proof says nothing about a uniform weighted Sobolev norm equivalence
for unbounded translations. It also supplies neither a uniform right
inverse nor a way around the measured-right-inverse obstruction discussed
in Section 8. The local analysis can be formulated at node zero, while its
norms and estimates still need their own proofs for that fixed realization.

## 11. Hamiltonian signs and the four-chord dictionary

The restored field argument and geometric orbit notation in the manuscript
were checked against the actual native finite-count definitions. There is
no additional analytic change of datum hidden in the Hamiltonian sign.

At the pinned TauCeti revision
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`,
[`Geometry/Symplectic/Hamiltonian/Manifold.lean`](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Hamiltonian/Manifold.lean)
defines `SmoothTwoForm.IsHamiltonianVectorField` by
`ω(X,v) = dH(v)`; `IsNondegenerate.eval₂_hamiltonianVectorField`
proves this identity for its constructed vector field. The manuscript
explicitly uses `ω(X,v) = −dH(v)`. Accordingly, the native function
`firstSphereHeightHamiltonian ε = −ε x` and the paper's `Hε = +ε x`
determine the **same** physical vector field.

This is also visible without convention inference in the native source:
`TrineHeightChords.lean::firstSphereHeight_vectorField` gives the first-factor
generator `(0, εz, −εy)`. Its `firstAxisRotation` is

\[
 (x,y,z)\longmapsto
 \bigl(x,\;y\cos(\varepsilon t)+z\sin(\varepsilon t),\;
 z\cos(\varepsilon t)-y\sin(\varepsilon t)\bigr),
\]

the exact rotation by `−εt` used in the paper. All other sphere factors are
fixed. The sign difference therefore requires a convention dictionary,
not continuation or any new analytic adapter.

With `x₀ = C₊(0)`, the four native `Bool × Bool` labels have the following
literal geometric interpretation, from `globalArcEndPoint`, `endAngle`,
and the proved `nativeHeightFourChord_swap` and
`nativeHeightFourChord_reversal`:

| Native label | Geometric chord | Paper's earlier height label |
|---|---|---|
| `(false,false)` | `x₀ = C₊(0)` | `M₊` |
| `(true,false)` | `Px₀ = C₋(0)` | `M₋` |
| `(false,true)` | `ρx₀ = C₊(π)` | `m₊` |
| `(true,true)` | `Pρx₀ = C₋(π)` | `m₋` |

Calling the labels maxima or minima depends on which Hamiltonian function
is written. The orbit labels avoid that convention-dependent description
while preserving the actual chords.

The paper writes `x → y` for negative-to-positive longitudinal ends and
puts the count in row `y`, column `x`. The native strip type lists the
positive end as `input` and the negative end as `output`. Thus the paper's
matrix is the transpose of `nativeHeightFiniteMatrix`, exactly as proved
in `TrineHeightFiniteDifferentialConvention.lean` by
`nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose`. This changes
only matrix indexing: the strip, oriented relative class and coefficient
stay fixed. Matrix vanishing is unchanged, and the same diagonal entry of
the square is unchanged because `(Aᵀ)² = (A²)ᵀ` over the coefficient field.

Finally, the displayed orbit matrix and reversal relations are consistent:
if `Dx₀=a Px₀` and `D(Px₀)=b x₀`, reversal carries the first fibre to
`Pρx₀ → ρx₀` and the second to `ρx₀ → Pρx₀`. Hence the remaining coefficients
satisfy `d=γa` and `c=ηb`, with the endpoint units already constructed by the
native coefficient comparison. The one diagonal equation is `ba=0` and
the swap relation is `b=βσ(a)`, yielding all four zeros.

## 12. New upstream TauCeti gluing: real proofs, with explicit remaining adapters

This audit examines the actual theorem statements and proofs at TauCeti
revision `a76c352bdc18d47c5e5c740c18f398d1015b675f`, beyond the project's
current pin `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. It is separate from
the earlier roadmap search. The new files contain substantive analytic
constructions. No dependency upgrade is made here, and no new Open action is
recommended merely to import them.

### A general strip theorem is the closest linear match

The strongest candidate for the actual boundary problem is
[`Analysis/Sobolev/Strip/Glued/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Analysis/Sobolev/Strip/Glued/Basic.lean),
especially
`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_jetOperator_gluedCoeff`.
Its source space is an arbitrary `jetClosure p S`, where the section space
`S` has `HasLpJets`, is invariant under longitudinal translation, and is
invariant under cutoffs. The exponent satisfies `1 ≤ p`. This permits fixed
Lagrangian boundary planes; the theorem is not restricted to periodic
cylinders.

The supplied coefficient fields `M₁` and `M₂` must be essentially bounded,
and their relevant ends must converge uniformly in the transverse coordinate
to the same limit `M(t)`. The component operators on the **same** jet closure
must have supplied bounded right inverses `Q₁` and `Q₂`. The glued field is
literally `M₁(s+R,t)` for `s<0` and `M₂(s−R,t)` for `s≥0`. For all sufficiently
large `R`, the theorem constructs a right inverse with norm at most
`4(‖Q₁‖+‖Q₂‖)`. Its proof assembles translated cutoffs, estimates the
commutator, and corrects an approximate inverse by the Neumann argument.
These are proved operations, not a record containing the desired conclusion.

However, the current project already contains the same analytic mechanism in
its own fixed-boundary Sobolev realization:

- `StripGluingOperator.lean::norm_strip_splice_error_le` proves the cutoff
  commutator estimate, including the coefficient comparison error and the
  term proportional to the cutoff derivative divided by neck length.
- `StripGluingInverse.lean::eventually_exists_uniform_rightInverse_of_splice`
  combines exact target partition, component inverses, uniform patching and
  cutting bounds, and a vanishing operator error to construct uniformly
  bounded right inverses.
- `StripGluingAnalytic.lean::eventually_exists_unique_stripEquation_zero_of_capping`
  already combines these bounds with the actual coordinate strip equation,
  coefficient and derivative estimates, exponential residual, and Newton
  correction. It proves existence and local uniqueness in the right-inverse
  range.

These are mathematical overlaps, not a claim that the two implementations
have definitionally identical types. Using the newer upstream theorem may
be a sensible future consolidation. It does not supply the geometric
identifications still required by the current Open inverse actions.

The native source in `NativeInterface/V2/StripSpaces.lean` uses the weighted
jet `exp(δ|s|)·(ξ,∂sξ,∂tξ)` and the closure of smooth compactly supported
sections whose boundary values lie in planes depending on `s`. This raw
section space is not translation invariant when the planes vary. An
application of the upstream theorem therefore needs the correct flattening
and weighting maps, their operator identities, and norm bounds uniform in
the gluing parameter. Existing fixed-plane weighted equivalences do not, by
themselves, prove this full actual-carrier comparison. The source review
found no current `JainFirst` adapter to `jetClosure`, `HasLpJets`, or
`IsCutoffInvariant` that closes that gap.

For continuation, the remaining contract also fixes the phase condition.
`Unconditional/ContinuationBreakingIndex/OriginalInverse.lean` consumes an
inverse on the actual native weighted section space whose range is exactly
the prescribed phase kernel. The continuation end-breaking action asks for
the state-plus-parameter derivative on that slice; the composition action
asks for uniformity over the actual continuation parameters and pairs. An
arbitrary right inverse of an abstract glued operator supplies neither this
range identity nor the uniform phase comparison. The already constructed
retained ordinary-stage inverse in
`Unconditional/StageGluing/RightInverse/Retained/Main.lean` is also existing
work, so it cannot be counted again as a saving from upstream reuse.

### Nonlinear cylinder gluing and its exact coverage statement

[`Geometry/Symplectic/Floer/Gluing.lean`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Geometry/Symplectic/Floer/Gluing.lean)
proves
`SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`.
It uses a finite-dimensional symplectic vector space, periodic Hamiltonian
and almost complex data, cylinder `W¹,q` corrections with `2<q<∞`, supplied
component right inverses, uniform bounds on `J`, its target derivative and
the Hamiltonian zeroth-order derivative, Lipschitz derivative bounds, and
uniform first-derivative exponential convergence to the common orbit.

For large neck length, it constructs an inverse of the actual preglue
linearization with bound `8(‖Qᵤ‖+‖Qᵥ‖)`, then an actual weak Floer solution
whose correction has exponentially small norm. Uniqueness is in a fixed
small ball **within the chosen inverse range**. The constants are built in
the proof from the component inverses, nonlinear estimates, and residual.

The companion
[`Geometry/Symplectic/Floer/Pregluing/Gluing.lean`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Geometry/Symplectic/Floer/Pregluing/Gluing.lean)
contains two further useful results. With its additional classical smoothness,
periodicity, and almost complex hypotheses,
`exists_eventually_exists_floerOperator_eq_zero_preglue` gives a classical
periodic Floer solution. More significantly,
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`
parametrizes nearby weak solutions by their kernel component
`ξ−Q(Dξ)`. In a radius uniform in `R`, two solutions satisfy a Lipschitz
comparison with constant `2`, and every kernel vector of norm at most half
that radius is attained.

This is genuine local surjectivity for a fixed preglued map. The theorem does
not place every solution close to the broken trajectory in that Sobolev ball
around some preglue. It does not identify kernel directions with the gluing
parameter, impose the original phase slice, or produce the quotient collar
required for exhaustive boundary counting. The source itself distinguishes
those tasks. For the present disc boundary, one also still needs the actual
curved target, Lagrangian boundary conditions, marked attachment, and scale
normalization. A fixed-`R` cylinder kernel parametrization cannot be cited as
the missing marked-disc collar or its exhaustive-end theorem.

### Plane gluing changes both the source surface and the norm

[`Geometry/Symplectic/Floer/Plane/Sobolev/Gluing.lean`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Geometry/Symplectic/Floer/Plane/Sobolev/Gluing.lean)
proves
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`
and its stabilized version. These are linear inverse-gluing theorems for a
plane conformal `H¹` source and a cylinder `H¹` source, with `L²` targets.
Matching ends are expressed through the exponential conformal chart and its
coefficient transfer. Component inverses and coefficient convergence are
inputs. For a common coefficient bound, the theorem supplies a small
tolerance and uniform inverse bound for actual glued fields close to the two
component fields in the prescribed regions.

This is useful conformal analysis, but there is no Lagrangian boundary,
marked boundary disc, disc phase condition, or nonlinear correction in this
file. Its exponent is `2`, whereas the current native disc-face contract uses
the specified weighted `W¹,⁴` realization and original target. Transferring a
uniform bound between these norms is a mathematical obligation, not a change
of notation.

In particular,
`DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean::ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face`
already rules out a particular uniform bound: on the stated existing face,
fixed ordinary `W` realization and scales `ε=exp(−3R)`, no fixed bound works
for all large `R`. It does not rule out surjectivity, other norms, or every
possible gluing construction. Conversely, an upstream conformal `L²` theorem
does not bypass that proved obstruction for the specified ordinary native
norm. Any proposed transfer must explicitly satisfy the original contract
or motivate a sound revision of it together with its consumers.

### Automatic stabilizers do not prove an inverse on the required slice

[`Analysis/Sobolev/Strip/Stabilizer.lean`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Analysis/Sobolev/Strip/Stabilizer.lean)
constructs bounded-support stabilizers, rather than assuming them.
`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero` takes a
Fredholm map from a Banach space to strip `Lᵖ`, with `1≤p<∞`, and constructs
a finite-dimensional topological complement of its range whose elements
vanish outside a common bounded longitudinal region. The stabilized map
has a bounded right inverse.

`exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm`
then glues two matching Fredholm pieces on the translation- and
cutoff-invariant jet closure. It constructs the stabilizers and uniformly
bounded right inverses of the **stabilized** operators. This can save a
separate cokernel-complement construction in a problem that permits
obstruction variables. It does not make the original unstabilized operator
surjective. The current disc-slice and continuation contracts ask for an
inverse on the stated original slice and target, so deleting the stabilizer
variables would need its own argument. Where the component operators are
already known to be onto, the unstabilized gluing mechanism is already
available in the project.

### Accounting verdict

These new sources are materially stronger than a roadmap and merit keeping
as implementation references. The general strip theorem is the closest
match; its applicability should not be dismissed merely because other
upstream results use cylinders. Nevertheless, this audit identifies **zero
current Open actions that they close without a remaining geometric adapter**.
The overlap with already proved commutator, inverse, and nonlinear-correction
tools is substantial. The remaining work is the actual weighted curved
carrier, its phase and parameter dependence, and, for the marked disc,
exhaustive local boundary coverage. None is supplied by the reviewed upstream
theorems. Importing an upstream theorem and listing those requirements as new
Open adapters would reproduce the workload-accounting problem that prompted
this audit.

## 13. The outgoing compact comparison: exact remaining adapter scope

This targeted continuation of the audit asks whether the new
`transverse-test-image--compact-outgoing-family-attachment` action can be
removed by applying the existing Hamiltonian-image machinery. The inspected
project source is still pinned to
`14389c1bebb71335e2ad8bbecb51409c475c9fc8`. The answer is **not yet**. Several
important pieces are already proved, so this should not be priced as a new
Floer invariance theory; the actual required transport is nevertheless not
one of the existing carrier theorems.

Write `L` for the vertex constraint, `K` for
`edgeStage (insert e s)`, and `Φ` for the actual outgoing ambient map.
`NativeCylindricalEndAmbientMap.nativeTraceEdgeEndHomeomorph_image_edgeStage_insert`
proves that the outgoing upper support is exactly `Φ(K)`. The index in the
original three-end packet is `(insert e s,true)`. The ordinary datum is on
`(L,K)`, while the retained selected outgoing datum `Q` is on `(L,Φ(K))`.
No source result identifies `Φ(L)` with `L`.

### Why the two existing straightening directions do not close this case

The
[`HamiltonianImageStripData`](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/HamiltonianImageStripData.lean),
`HamiltonianImageStripMaps`, `HamiltonianImageStripCarriers`, and
`HamiltonianImageStripWeights` files are genuine equation, carrier, energy,
quotient and coefficient constructions. They use the flow of the **same
datum whose equation is being transformed**. The final-time transformation
`u(s,t) ↦ Flow_Q(t,1)(u(s,t))` makes its Hamiltonian zero, fixes the upper
support `Φ(K)`, and moves the lower support to `Flow_Q(0,1)(L)`. It therefore
does not yield the required pair `(L,K)`.

The complementary
[`ChordFlowUntwisting`](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Floer/V4/PairExistence/ChordFlowUntwisting.lean)
construction uses `u(s,t) ↦ Flow_Q(t,0)(u(s,t))`. It fixes the lower support
and gives the upper support `Flow_Q(0,1)⁻¹(Φ(K))`. There is no retained
identity `Flow_Q(0,1)=Φ`: `Q` is the independently selected end datum, and
`Φ` is the prescribed geometric shear/rotation map. Replacing one by the
other would change the actual comparison problem.

`HamiltonianImageStripMaps.chordFrameMap` itself permits arbitrary continuous
choices of start and finish times along a chosen flow. Its derivative,
residual, and actual-strip theorems specialize to own-flow straightening.
A continuous map of compactified squares is not yet a theorem about the
original solution carrier. Similarly, the modules
`MovingHamiltonianGaugeTransport` and
`ParameterizedHamiltonianGaugeTransport` concern source-disc gauges and
Hamiltonian covector jets; their gauge does not move the target boundary
pair.

`NativeCylindricalEndGraphNormalization` explicitly treats `(s,false)` in
all four public heads. `NativeCylindricalEndWeightedImage` includes true
ends, but again moves the lower support by `Q`'s own final-time flow and
retains the original outgoing upper support. Neither is the missing
ordinary-to-true-end comparison. The parallel source-specific audit in
`comparison-reduction-round2.md` records the same distinction.

### A concrete reusable construction, with its missing pieces exposed

The desired coordinate change is `v(s,t)=Φ_t⁻¹(u(s,t))`, where `Φ_0=id`
and `Φ_1=Φ`. The project supplies the actual homotopy, the two local
Hamiltonian flows, their smoothness and symplecticity, and the final support
identity. One must package its generator `G_t` and identify its flow with
this literal composite. With the native convention `ι_Xω=+dH`, the
transformed data are

\[
H'_t=(H_{Q,t}-G_t)\circ\Phi_t,\qquad
J'_t=d\Phi_t^{-1}\,J_{Q,t}(\Phi_t\cdot)\,d\Phi_t.
\]

These formulas come from the chain rule for
`∂_t u−X_H(u)`; no compactness or gluing theorem is needed for this
coordinate calculation. They are a proposed implementation formula here,
not an already checked new Lean declaration.

One substantial proof can be reused exactly: give an auxiliary `StripData`
the Hamiltonian `G_t` and the original complex family of `Q`. Then
`ChordFlowFamily.chordFlowPulledFamily` and
`ChordFlowEnergy.chordFlowPulledStructure_compatible` construct the required
jointly smooth compatible `J'`, once the flow is identified with `Φ_t`.
This avoids re-proving the tangent-bundle smoothness of a time-dependent
pulled almost complex family. Replace the auxiliary straightened datum's
zero Hamiltonian by the displayed `H'`. The new nonzero-Hamiltonian
covariance still has to be proved.

The remaining scope is therefore concrete:

| Layer | Existing producer | Actual missing attachment |
| --- | --- | --- |
| Prescribed isotopy | `nativeTraceEdgeEndHomotopy`, the rotation/shear Hamiltonian flows, exact time-one support | Its jointly smooth full-dart Hamiltonian generator and flow identity for all transverse times |
| Transformed equation | `chordFlowPulledFamily`, compatibility, general flow chain rules | The `H'` datum and exact residual identity for the independently retained `Q` |
| Actual generators and strips | Compact-open flow-map continuity, inverse-flow identities, own-flow strip homeomorphisms | Full transformed chord paths, both labelled boundaries, energy, nonstationarity, translation quotient and isolated-fibre readback for this different datum |
| Integral coefficients | `ClockedSquareCoefficientGauge`, original outgoing image branes | Apply the same boundary-disc evaluations to `Φ_t⁻¹`, retain a single full-chord endpoint gauge, and match the original outgoing normalization |
| Weighted state operators | `StripAnalysis.FibreGaugeConjugacy` | Inverse bounded `StripFibreMap`s, the actual trace planes and full first-jet coefficient intertwining at the original weight |
| Comparison families and selection | `exists_compactContinuationFamily`, retained native regularity and common-parameter tools | Attach both ordered families to these exact endpoints and derive regularity on this transported outgoing problem without changing the existing selections |

The coefficient layer does not need new relative-homology foundations.
[`ClockedSquareCoefficientGauge.exists_clockedSquare_endpoint_gauge`](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Pairwise/ClockedSquareCoefficientGauge.lean)
already treats an arbitrary continuous time-dependent target map, two
labelled boundary slices, the full chord ends, and equality of boundary-disc
evaluations. It gives one additive endpoint gauge for all squares. After
exponentiation this supplies the required endpoint units. It does not assert
equality of unnormalized open classes or equality of independently chosen
weights.

Likewise,
[`surjective_stripJetOperator_iff_of_fibreGauge`](https://github.com/gexahedron/unit-vector-flows-lean/blob/14389c1bebb71335e2ad8bbecb51409c475c9fc8/JainFirst/Native/StripAnalysis/FibreGaugeConjugacy.lean)
already transfers surjectivity on the actual completed spaces. Its inputs
include inverse bounded smooth fibre maps preserving the trace planes and
the exact first-jet intertwining equation. Neither pointwise invertibility
of `dΦ_t` nor a smooth target isotopy alone supplies those inputs. In
particular, derivative bounds along an actual strip must retain its chosen
native frames and weight; no norm-invariance claim is justified.

The existing `PaperContinuation.ordinary` constructor takes actual
`OrdinaryStageFamily` objects, not arbitrary transformed `StripData`.
`ordinaryToSelectedIncoming` treats the false end, and `selectedCompact`
compares members at the same end index. The displayed `H'` is not shown to
belong to any of those families. Applying the lower-level native regularity
machinery to it, with the original retained weight and endpoint spectrum,
remains an attachment to prove. No new abstract Sard–Smale theorem is
suggested, but the existing Proved paper-specific regularity record cannot
silently be extended to this additional constructor.

This is a finite collection of differential-geometric, carrier and
operator adapters with strong reusable inputs. It is substantially more
than supplying two arguments to `selectedCompactRelativeData`. No compiler
was invoked and no new transport implementation was claimed in this
targeted audit. Keeping its distinct Open record is therefore correct;
calling it an already discharged compact-data wrapper would hide real work.

## 14. Independent ledger result

The separately authored
`corrected-ledger-independent-review-round2.md` binds the final review to
the exact corrected JSON hashes. It independently checks 779 proposed nodes,
2,291 edges, 589 Proved, 180 Open and 10 Conditional, with eleven new records
all Open and all 599 surviving closed records preserved. Eight separate
source acceptances would return the Open count to 172. The added outgoing
attachment is one of the three additions without implementations. The
review distinguishes the genuine removal of all-stage autonomous
index-two work from the still-broadened compact homotopy constructions,
and reconfirms that the chosen paper chord `C_+(0)` is exactly the native
`(false,false)` chord.
