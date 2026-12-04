module

public import JainFirst.Unconditional.StagePerturbation.Visits
public import JainFirst.Unconditional.OrdinaryStage.Selection
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The Hilbert family of the height stages and its members of the class

Manuscript tex 2700–2712: the Cayley chart `J_C = J₀ (1 + C)(1 − C)⁻¹`, a countable dense family of
compatible directions with the prescribed support, a weighted ℓ²-sum, a small ball of a separable
Hilbert space; every member is round near the same chords and at the frozen boundary values.

* `exists_heightStagePerturbation`: the family, from the general `exists_nativeRelativeHilbertFamily`
  with base the reference `mixedStageRoundData a` and open set the free target of the collar.
* Translation to the original coordinates of the class: every member of the family is round at the
  two boundary times (`HeightStagePerturbation.boundary_round`, the class's `boundary_round`) and on
  open neighbourhoods of the chord graphs of every stage (`HeightStagePerturbation.ends_round`, the
  class's `ends_round`), and its Cayley coefficient vanishes off the free target
  (`HeightStagePerturbation.coefficient_eq_zero_of_not_mem`). The parameter `0` is the reference
  (`HeightStagePerturbation.data_zero`).
* `perturbedMember`: for a member `P` of the class and a parameter `p`, the member of the class with
  `fam.data p` at every height stage and `P.data s` at the other stages (the base stage `∅` and the
  full stage with disjoint final supports), built with `OrdinaryStageFamily.changeInterior`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Pt" E:max => (Dart E → UnitSphere)
local notation "σ" E:max => sphereProductForm (Dart E)
local notation "hω" E:max =>
  SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" E:max => potentialProductStructure (Dart E)

/-! ## Strip data equality -/

/-- Strip data with the same Hamiltonian and the same complex structure family are equal. -/
theorem stripData_eq_of {E : Type} [Fintype E] {A B : StripData (σ E)}
    (hH : A.hamiltonian = B.hamiltonian) (hJ : A.complexStructure = B.complexStructure) :
    A = B := by
  rcases A with ⟨HA, JA, tA, iA⟩
  rcases B with ⟨HB, JB, tB, iB⟩
  dsimp only at hH hJ
  subst hH hJ
  rfl

/-! ## The family -/

/-- The relative Hilbert family of the height stages exists for every closed collar. -/
theorem exists_heightStagePerturbation {E : Type} [Fintype E] (a : Dart E → Vec3)
    {U : Set (Pt E)} (hU : IsClosed U) : Nonempty (HeightStagePerturbation a U) := by
  have hComp (x : Pt E) :
      ((hω E).symplecticFormAt x).Compatible ((J₀ E).almostComplexStructureAt x) :=
    (Native.Slice.Block.productStructure_compatible (Dart E)).compatibleAt x
  let O := chordFlowFreeTarget (mixedStageRoundData a) U
  have hO : IsOpen O := isOpen_chordFlowFreeTarget (mixedStageRoundData a) (hω E) hU
  obtain ⟨K, χ, r, pair, hK, hχ, hr, hSupp, hH, hJs, hCoeff, hZero, hFrozen⟩ :=
    exists_nativeRelativeHilbertFamily (σ E) (hω E) (J₀ E) (sphereProductInclusion (Dart E))
      (sphereProductNormalize (Dart E)) (sphereProductAmbientOpen (Dart E)).isOpen
      (sphereProductInclusion_contMDiff (Dart E)) (contMDiffOn_sphereProductNormalize (Dart E))
      (fun x _ ↦ sphereProductInclusion_mem_ambientOpen (Dart E) x)
      (sphereProductNormalize_inclusion (Dart E)) hComp (mixedStageRoundData a) hO
      (show O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ from inter_subset_left)
  exact ⟨⟨K, χ, r, pair, hK, hχ, hr, hSupp, hH, hJs, hCoeff, hZero, hFrozen⟩⟩

namespace HeightStagePerturbation

variable {E : Type} [Fintype E] {a : Dart E → Vec3} {U : Set (Pt E)}
  (fam : HeightStagePerturbation a U)

/-- Every member of the family has the chord flow of the reference. -/
theorem chordFlow_data (p : HilbertParameters) :
    chordFlow (fam.data p) = chordFlow (mixedStageRoundData a) := by
  funext s t x
  unfold chordFlow chordVectorField
  rw [fam.sameHamiltonian p]

/-- **Boundary times (original coordinates).** Every member of the family has the round structure
at the two time-boundary slices, at every point: the free target only has interior times. -/
theorem boundary_round (p : HilbertParameters) {t : ℝ} (ht : t = 0 ∨ t = 1) (x : Pt E) :
    (fam.data p).complexStructure.tangentEndomorphism (t, x) = (J₀ E).toEndomorphism x := by
  apply fam.frozen p
  intro h
  rcases ht with rfl | rfl
  · exact lt_irrefl (0 : ℝ) h.1.1.1
  · exact lt_irrefl (1 : ℝ) h.1.1.2

/-- On the moving collar (original coordinates: the point flowed back to time `0` lies in `U`) every
member of the family has the round structure. -/
theorem round_of_mem_collar (p : HilbertParameters) (q : ℝ × Pt E)
    (hq : chordFlow (mixedStageRoundData a) q.1 0 q.2 ∈ U) :
    (fam.data p).complexStructure.tangentEndomorphism q = (J₀ E).toEndomorphism q.2 :=
  fam.frozen p q fun h ↦ h.2 hq

/-- **The perturbation vanishes off the free target.** The Cayley coefficient of every parameter is
zero at every time–target point outside the free target, in particular at the boundary times and on
the moving collar of the chords. -/
theorem coefficient_eq_zero_of_not_mem (p : HilbertParameters) (q : ℝ × Pt E)
    (hq : q ∉ chordFlowFreeTarget (mixedStageRoundData a) U) :
    nativeRelativeHilbertCoefficient (σ E) (J₀ E) (sphereProductInclusion (Dart E))
      (sphereProductNormalize (Dart E)) fam.support fam.cutoff
      ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) fam.radius) p) q = 0 :=
  nativeRelativeHilbertCoefficient_zero_of_cutoff (σ E) (J₀ E) (sphereProductInclusion (Dart E))
    (sphereProductNormalize (Dart E)) fam.support fam.cutoff _ q
    (by
      by_contra h
      exact hq ((fam.cutoff_support q).1 h))

/-- The parameter `0` is the round reference datum itself. -/
theorem data_zero : fam.data 0 = mixedStageRoundData a := by
  classical
  apply stripData_eq_of (fam.sameHamiltonian 0)
  apply ContMDiffAlmostComplexStructureFamily.ext
  intro q w
  have h := (fam.zero_round q).trans (mixedStageRoundData_tangentEndomorphism a q.1 q.2).symm
  show (fam.data 0).complexStructure.tangentEndomorphism q w =
    (mixedStageRoundData a).complexStructure.tangentEndomorphism q w
  exact DFunLike.congr_fun h w

variable {V : Type} [Fintype V] [DecidableEq E] (G : Graph V E)

/-- **Chord ends (original coordinates).** If the collar contains every chord start of every stage
in its interior, every member of the family is round on an open neighbourhood of the full chord
graph of every chord of every stage: the class's field `ends_round`. -/
theorem ends_round
    (hInt : ∀ (stage : Finset E) (g : mixedStageChord G (mixedStageRoundData a) stage),
      g.val chordStart ∈ interior U)
    (p : HilbertParameters) (stage : Finset E) :
    MixedStageCompatibleCoreRoundEnds G (fam.data p) stage := by
  intro g
  let g₀ : mixedStageChord G (mixedStageRoundData a) stage :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [fam.sameHamiltonian p] using hv t ht⟩
  let f (q : ℝ × Pt E) := chordFlow (mixedStageRoundData a) q.1 0 q.2
  have hf : Continuous f :=
    (chordFlow_contMDiff (mixedStageRoundData a) (hω E)).continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨f ⁻¹' interior U, isOpen_interior.preimage hf, ?_, ?_⟩
  · intro t ht
    change chordFlow (mixedStageRoundData a) t 0 (g₀.val (chordParameter t)) ∈ interior U
    rw [← chord_eq_flow (mixedStageRoundData a) (hω E) g₀ (chordParameter t),
      show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht),
      chordFlow_trans (mixedStageRoundData a) (hω E), chordFlow_self]
    exact hInt stage g₀
  · intro q hq
    exact fam.round_of_mem_collar p q (interior_subset hq)

end HeightStagePerturbation

/-! ## The members of the class -/

section Member

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters} {U : Set (Pt E)}

/-- The stage data of the perturbed member: the family's datum at the parameter `p` at every height
stage, the given member's datum at the other stages. -/
def perturbedData (P : OrdinaryStageFamily G φ a F aL) (fam : HeightStagePerturbation a U)
    (p : HilbertParameters) (s : Finset E) : StripData (σ E) := by
  classical
  exact if HeightStage G s then fam.data p else P.data s

theorem perturbedData_height (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) {s : Finset E}
    (hs : HeightStage G s) : perturbedData P fam p s = fam.data p := by
  unfold perturbedData
  exact ite_eq_left hs

theorem perturbedData_not_height (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) {s : Finset E}
    (hs : ¬ HeightStage G s) : perturbedData P fam p s = P.data s := by
  unfold perturbedData
  exact ite_eq_right hs

/-- The base stage is untouched. -/
theorem perturbedData_empty (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) :
    perturbedData P fam p ∅ = P.data ∅ :=
  perturbedData_not_height P fam p fun h ↦ h.1 rfl

/-- Same Hamiltonian as the given member at every stage. -/
theorem perturbedData_hamiltonian (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (s : Finset E) :
    (perturbedData P fam p s).hamiltonian = (P.data s).hamiltonian := by
  by_cases hs : HeightStage G s
  · rw [perturbedData_height P fam p hs, fam.sameHamiltonian p, P.height s hs]
  · rw [perturbedData_not_height P fam p hs]

/-- Round at the two time-boundary slices of every stage other than the base stage. -/
theorem perturbedData_boundary_round (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (s : Finset E) (hs : s ≠ ∅)
    (t : ℝ) (ht : t = 0 ∨ t = 1) (x : Pt E) :
    (perturbedData P fam p s).complexStructure.tangentEndomorphism (t, x) =
      (J₀ E).toEndomorphism x := by
  by_cases hh : HeightStage G s
  · rw [perturbedData_height P fam p hh]
    exact fam.boundary_round p ht x
  · rw [perturbedData_not_height P fam p hh]
    exact P.boundary_round s hs t ht x

/-- Round near the chord graphs of every stage at every height stage. -/
theorem perturbedData_ends_round (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U) (p : HilbertParameters)
    (s : Finset E) (hs : HeightStage G s) (stage : Finset E) :
    MixedStageCompatibleCoreRoundEnds G (perturbedData P fam p s) stage := by
  rw [perturbedData_height P fam p hs]
  exact fam.ends_round G hU.2 p stage

/-- **The perturbed member.** For a member `P` of the class, a family `fam` with a collar of all chord
starts and a parameter `p`, the member of the class with exactly the data function `perturbedData`. -/
def perturbedMember (P : OrdinaryStageFamily G φ a F aL) (fam : HeightStagePerturbation a U)
    (hU : FrozenCollars G a U) (p : HilbertParameters) : OrdinaryStageFamily G φ a F aL :=
  P.changeInterior (perturbedData P fam p) (perturbedData_empty P fam p)
    (perturbedData_hamiltonian P fam p) (perturbedData_boundary_round P fam p)
    (perturbedData_ends_round P fam hU p)

theorem perturbedMember_data (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U) (p : HilbertParameters) :
    (perturbedMember P fam hU p).data = perturbedData P fam p :=
  rfl

/-- At every height stage the perturbed member has the family's datum. -/
theorem perturbedMember_height (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U) (p : HilbertParameters)
    {s : Finset E} (hs : HeightStage G s) : (perturbedMember P fam hU p).data s = fam.data p :=
  perturbedData_height P fam p hs

/-- At the base stage and at the full stage with disjoint final supports the perturbed member has
the given member's datum. -/
theorem perturbedMember_not_height (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U) (p : HilbertParameters)
    {s : Finset E} (hs : ¬ HeightStage G s) : (perturbedMember P fam hU p).data s = P.data s :=
  perturbedData_not_height P fam p hs

/-- The parameter `0` gives the round reference datum at every height stage. -/
theorem perturbedMember_zero_height (P : OrdinaryStageFamily G φ a F aL)
    (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U) {s : Finset E}
    (hs : HeightStage G s) : (perturbedMember P fam hU 0).data s = mixedStageRoundData a := by
  rw [perturbedMember_height P fam hU 0 hs, fam.data_zero]

/-- Members of the class with the same data function are equal (the other fields are proofs). -/
theorem ordinaryStageFamily_eq_of_data {P Q : OrdinaryStageFamily G φ a F aL}
    (h : P.data = Q.data) : P = Q := by
  rcases P with ⟨dP, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩
  rcases Q with ⟨dQ, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩
  dsimp only at h
  subst h
  rfl

variable (G φ) in
/-- **The parameter `0` gives the round reference member.** Built from the explicit member
`ordinaryStageWitness` of node `ordinary-stage-data`, the perturbed member at the parameter `0` is
that member itself. -/
theorem perturbedMember_zero_witness (hE : Nonempty E) (ha : GenericHeightAxes G φ a)
    (hε : 0 < ε) (hπ : ε < Real.pi) (fam : HeightStagePerturbation a U)
    (hU : FrozenCollars G a U) :
    perturbedMember (ordinaryStageWitness G φ a F aL hE ha hε hπ) fam hU 0 =
      ordinaryStageWitness G φ a F aL hE ha hε hπ := by
  apply ordinaryStageFamily_eq_of_data
  funext s
  by_cases hs : HeightStage G s
  · rw [perturbedMember_height _ fam hU 0 hs, fam.data_zero, ordinaryStageWitness_data,
      ordinaryStageWitnessData_height G φ a F aL hs]
  · exact perturbedMember_not_height _ fam hU 0 hs

end Member

end JainFirst.Unconditional.StagePerturbation
