module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.Native.NativeRelativeHilbertFamily

/-!
# Globally permitted perturbations of the height stages: statements (no proofs)

Blueprint action `mixed-regularity--admissible-perturbation-region` ("Construct globally permitted
perturbations"): construct the paper-admissible proper-stage perturbation family covering the required
actual visits while preserving complete ends, for the class `OrdinaryStageFamily G φ a F aL` of node
`ordinary-stage-data`.

Manuscript (`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`): tex 757–766 (the structure is
fixed at the two boundary times; perturbations at interior times give ordinary strip transversality by
the injective-point argument of FHS95 §§4–5) and the construction in the proof of `lem:vertex`, tex
2609–2712 without its two extra symmetries: closed neighbourhoods `𝒦` of the chords on which the
structure stays round, every nonstationary strip leaves `𝒦` (local exactness), perturbations at
interior times supported outside `𝒦`, time-slice-injective regular points, and the family: a dense
countable family of compatible directions with the prescribed support, a weighted ℓ²-sum and the Cayley
chart `J_C = J₀ (1 + C)(1 − C)⁻¹` on a small ball of a separable Hilbert space.

What is fixed and why:

* All height stages of all members have the literal Hamiltonian of the reference
  `mixedStageRoundData a`, whose structure is the round `J₀`. `StripData` carries no branes, so the
  reference datum is the same at every height stage; only the chords depend on the stage. The class
  asks each height stage to be round near the chord graphs of **every** stage (`ends_round`), so the
  closed collar `U` contains the chord starts of the reference at every stage (`FrozenCollars`). All
  chord graphs are orbits of the one height flow, so the moving collar
  `{(t, x) | chordFlow t 0 x ∈ U}` of the single set `U` contains all of them.
* One parameter space `Λ = HilbertParameters` and **one** family (`HeightStagePerturbation`) serve all
  height stages: the member at the parameter `p` has `fam.data p` at every height stage and keeps the
  given member at the base stage `∅` and at the full stage with disjoint final supports.
* The free target `chordFlowFreeTarget (mixedStageRoundData a) U` is in the original time–target
  coordinates: interior times `t ∈ (0, 1)` and points `x` with `chordFlow t 0 x ∉ U`. The family is
  frozen (round) off it, which gives the class's `boundary_round` and `ends_round`.
* The required visits (`RequiredVisits`): every nonstationary strip has an open nonempty set of
  regular time-slice-injective points of the open strip whose time–target value lies in the free
  target. They are stated for **every** member of the class (`MemberVisits`), which is stronger than
  for the family members.

Collars and family are chosen from the axes `a` alone, before the local packet and the member.
Proofs: `Collars.lean`, `Visits.lean`, `Family.lean`, `Main.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## The perturbation family of the height stages -/

/-- A relative Hilbert family of strip data for the height stages, with the closed collar `U` of
chord starts: the analogue of `RoundGraphRelativeHilbertPair` for the mixed-stage reference
`mixedStageRoundData a` (all height stages have this reference; the branes `G.vertexConstraint` and
`edgeStage s` enter only through the chords, whose starts the collar contains). Fields: the compact
support and the smooth cutoff of the ambient fields, the radius of the parameter ball, the data, the
literal Hamiltonian of the reference, joint smoothness in the parameter, the Cayley coefficient
formula around `J₀`, the round structure at the parameter `0`, and the round structure off the free
target. -/
structure HeightStagePerturbation {E : Type} [Fintype E] (a : Dart E → Vec3)
    (U : Set (Dart E → UnitSphere)) where
  support : Compacts (ℝ × (Dart E → Vec3))
  cutoff : ℝ × (Dart E → Vec3) → ℝ
  radius : ℝ
  data : HilbertParameters → StripData (sphereProductForm (Dart E))
  coverage : Icc (0 : ℝ) 1 ×ˢ range (sphereProductInclusion (Dart E)) ⊆
    interior (support : Set (ℝ × (Dart E → Vec3)))
  smoothCutoff : ContDiff ℝ ∞ cutoff
  radius_pos : 0 < radius
  cutoff_support : ∀ q : ℝ × (Dart E → UnitSphere),
    cutoff (q.1, sphereProductInclusion (Dart E) q.2) ≠ 0 ↔
      q ∈ chordFlowFreeTarget (mixedStageRoundData a) U
  sameHamiltonian : ∀ p, (data p).hamiltonian = (mixedStageRoundData a).hamiltonian
  jointSmooth : JointStripComplexSmooth (fun p ↦ (data p).complexStructure)
  coefficient : ∀ q : HilbertParameters × (ℝ × (Dart E → UnitSphere)),
    (fun C : TangentSpace (sphereProductModel (Dart E)) q.2.2 →L[ℝ]
        TangentSpace (sphereProductModel (Dart E)) q.2.2 ↦
      C.toLinearMap ∈
          ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate.symplecticFormAt
            q.2.2).compatibleCayleyBall
          ((potentialProductStructure (Dart E)).almostComplexStructureAt q.2.2) ∧
        (data q.1).complexStructure.tangentEndomorphism q.2 =
          (potentialProductStructure (Dart E)).toEndomorphism q.2.2 * (1 + C) *
            Ring.inverse (1 - C))
      (nativeRelativeHilbertCoefficient (sphereProductForm (Dart E))
        (potentialProductStructure (Dart E)) (sphereProductInclusion (Dart E))
        (sphereProductNormalize (Dart E)) support cutoff
        ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) radius) q.1) q.2)
  zero_round : ∀ q : ℝ × (Dart E → UnitSphere),
    (data 0).complexStructure.tangentEndomorphism q =
      (potentialProductStructure (Dart E)).toEndomorphism q.2
  frozen : ∀ (p : HilbertParameters) (q : ℝ × (Dart E → UnitSphere)),
    q ∉ chordFlowFreeTarget (mixedStageRoundData a) U →
      (data p).complexStructure.tangentEndomorphism q =
        (potentialProductStructure (Dart E)).toEndomorphism q.2

/-! ## The statements -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The required actual visits of the stage `s` of the datum `A`: every nonstationary strip of `A`
between chords of the stage pair `(G.vertexConstraint, edgeStage s)` has an open nonempty set `W` of
points of the open strip whose time–target value lies in the free target of the collar `U` (interior
time, outside the moving collar), where the time derivative is nonzero and the time–target map is
injective in the filter sense of the template (`exists_roundGraphRelativeHilbertPairs`). -/
def RequiredVisits (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (A : StripData (sphereProductForm (Dart E))) (s : Finset E) : Prop :=
  ∀ (input output : mixedStageChord G A s) (u : Strip A input output), u.Nonstationary →
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧
      ∀ z ∈ W, z ∈ Floer.openStrip ∧
        (z.2, stripMap u.map z) ∈ chordFlowFreeTarget (mixedStageRoundData a) U ∧
        stripTimeDerivative A u.map z ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z

/-- A closed collar containing, in its interior, the start of every chord of the reference
`mixedStageRoundData a` at every stage (in particular every chord of every height stage of every
member: the chords depend only on the Hamiltonian and the branes). -/
def FrozenCollars (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) : Prop :=
  IsClosed U ∧ ∀ (stage : Finset E) (g : mixedStageChord G (mixedStageRoundData a) stage),
    g.val chordStart ∈ interior U

/-- The required visits for **every** member of the class, at every height stage. -/
def MemberVisits (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) : Prop :=
  ∀ {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (Q : OrdinaryStageFamily G φ a F aL) (s : Finset E), HeightStage G s →
      RequiredVisits G a U (Q.data s) s

/-- Complete ends are preserved: for every member `P` of the class, every parameter `p` gives a
member of the class whose height stages are `fam.data p` and whose other stages (the base stage `∅`
and the full stage with disjoint final supports) are those of `P`; the parameter `0` gives the round
reference at the height stages; and the required visits hold at every height stage. -/
def FamilyMembers (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (fam : HeightStagePerturbation a U) : Prop :=
  ∀ {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (P : OrdinaryStageFamily G φ a F aL),
    ∃ member : HilbertParameters → OrdinaryStageFamily G φ a F aL,
      (∀ (p : HilbertParameters) (s : Finset E), HeightStage G s → (member p).data s = fam.data p) ∧
      (∀ (p : HilbertParameters) (s : Finset E), ¬ HeightStage G s →
        (member p).data s = P.data s) ∧
      (∀ s : Finset E, HeightStage G s → (member 0).data s = mixedStageRoundData a) ∧
      ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
        RequiredVisits G a U ((member p).data s) s

/-- Action `mixed-regularity--admissible-perturbation-region`. For generic axes there are a closed
collar of all chord starts and one Hilbert family of height-stage data, chosen from the axes alone,
such that the visits hold for every member of the class and every parameter gives a member of the
class (for every local packet and every given member) with the family's datum at the height stages. -/
def AdmissiblePerturbationRegion : Prop :=
  ∀ a : Dart E → Vec3, GenericHeightAxes G φ a →
    ∃ U : Set (Dart E → UnitSphere), FrozenCollars G a U ∧ MemberVisits G φ a U ∧
      ∃ fam : HeightStagePerturbation a U, FamilyMembers G φ a U fam

end JainFirst.Unconditional.StagePerturbation
