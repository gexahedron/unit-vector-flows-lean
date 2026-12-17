module

public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.Floer.V4.PairExistence.StripChordGraphTails
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-!
# The closed CR identity on the actual straightened tail

The time–target graph condition fixes the structure on every time in the
actual tail. Hamiltonian covariance and continuity give the autonomous CR
identity there, including both brane sides.
-/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section ClosedEquation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "v" => stripMap (Strip.map (chordFlowStraightenedStrip hform u))
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

/-- The reference equation on the original closed-strip derivatives needs
the pulled structure identity only along the selected end of this actual map. -/
theorem chordFlowStraightened_tail_cr_closed {J : SmoothAlmostComplexStructure I M}
    (out : Bool)
    (hJ : ∀ᶠ s : ℝ in F out, ∀ t ∈ T, ∀ w : TangentSpace I (v (s, t)),
      chordFlowPulledStructure P hform.isNondegenerate (v (s, t)) t w = J (v (s, t)) w) :
    ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      mfderivWithin Hₛ I v S (s, t) (0, 1) = J (v (s, t)) (mfderivWithin Hₛ I v S (s, t) (1, 0)) := by
  let d := mfderivWithin Hₛ I v S
  have hs : ContMDiffOn Hₛ I ∞ v S := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hform u).smooth
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have htan (w : ℝ × ℝ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (v z) (d z w)) S := by
    let lift (z : ℝ × ℝ) := (tangentBundleModelSpaceHomeomorph Hₛ).symm (z, w)
    have hc : Continuous lift :=
      (tangentBundleModelSpaceHomeomorph Hₛ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl hS.uniqueMDiffOn).comp hc.continuousOn (fun _ hz ↦ hz)
  let f (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (d z (0, 1))
  let g (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (J (v z) (d z (1, 0)))
  have hg : ContinuousOn g S := by
    have h := (J.toEndomorphism.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
      (hs.of_le (by simp))
    exact (h.clm_bundle_apply (contMDiffOn_zero_iff.2 (htan (1, 0)))).continuousOn
  filter_upwards [hJ] with s hjs
  let slice (t : ℝ) : ℝ × ℝ := (s, t)
  have hc : Continuous slice := continuous_const.prodMk continuous_id
  have hm : MapsTo slice T S := fun _ ht ↦ ⟨mem_univ _, ht⟩
  have hEq : EqOn (f ∘ slice) (g ∘ slice) (Ioo (0 : ℝ) 1) := by
    intro t ht
    let z := slice t
    have ho : z ∈ openStrip := ht
    have hns : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
    have hD : d z = mfderiv Hₛ I v z := mfderivWithin_of_mem_nhds hns
    have h := chordFlowStraightenedMap_equation hform.isNondegenerate u ho
    change Add.add (α := E) (mfderiv Hₛ I v z (1, 0))
      (chordFlowPulledStructure P hform.isNondegenerate (v z) t
        (mfderiv Hₛ I v z (0, 1))) = 0 at h
    rw [hjs t (Ioo_subset_Icc_self ht), ← hD] at h
    let A := J.toEndomorphism (v z)
    have he : (A (d z (0, 1)) : E) = -(d z (1, 0) : E) := eq_neg_of_add_eq_zero_right h
    have he' := congrArg (fun x : E ↦ (A x : E)) he
    have hsq : (A (A (d z (0, 1))) : E) = -(d z (0, 1) : E) := J.apply_apply _ _
    have hneg : (A (-(d z (1, 0) : E)) : E) = -(A (d z (1, 0)) : E) :=
      map_neg A (d z (1, 0))
    exact congrArg (TotalSpace.mk' E (v z)) (neg_injective (hsq.symm.trans (he'.trans hneg)))
  have hclose : T ⊆ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
  intro t ht
  have h := hEq.of_subset_closure ((htan (0, 1)).comp hc.continuousOn hm)
    (hg.comp hc.continuousOn hm) Ioo_subset_Icc_self hclose ht
  exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) h

end ClosedEquation

section Height

variable {D : Type} [Fintype D]

local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "σ" => sphereProductForm D
local notation "J₀" => potentialProductStructure D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

/-- A height rotation preserves round structure at a point as soon as the
selected strip structure is round at that point of the forward time map. -/
theorem chordFlowPulledStructure_eq_round_at_height (B : StripData σ) (a : D → Vec3)
    (hB : chordVectorField B = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight a))
    (t : ℝ) (x : Mₛ)
    (hJ : B.complexStructure.tangentEndomorphism (t, chordFlow B 0 t x) =
      (J₀).toEndomorphism (chordFlow B 0 t x)) (w : TangentSpace Iₛ x) :
    chordFlowPulledStructure B (hσ).isNondegenerate x t w = (J₀).toEndomorphism x w := by
  let e := chordFlowTangentTransport B (hσ).isNondegenerate x t
  let r := TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) (t - 0))
  have hr : chordFlow B 0 t = r := chordFlow_eq_productRotation_of_height B a hB 0 t
  have hcomm := (SmoothAlmostComplexStructure.eq_pullback_iff r J₀).1
    (TiltedTorus.pullback_productRotation_J₀ (fun d ↦ sphereHeightRotation (a d) (t - 0))).symm x w
  have hE (v : TangentSpace Iₛ x) : e v = mfderiv Iₛ Iₛ r x v :=
    (chordFlowTangentTransport_apply B (hσ).isNondegenerate x t v).trans (by rw [hr])
  change e.symm (B.complexStructure.tangentEndomorphism (t, chordFlow B 0 t x) (e w)) = _
  rw [← e.symm_apply_apply ((J₀).toEndomorphism x w)]
  apply congrArg e.symm
  rw [hJ, hE, hE, hr]
  exact hcomm.symm

/-- For the actual height Hamiltonian, a round chord-graph neighbourhood is
enough for the reference CR identity on the straightened native tail. -/
theorem chordFlowStraightened_round_tail_cr (B : StripData σ) (a : D → Vec3)
    (hB : chordVectorField B = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight a))
    {L₀ L₁ : Set Mₛ} {input output : HamiltonianChord B L₀ L₁}
    (u : Strip B input output) (out : Bool) {U : Set (ℝ × Mₛ)} (hU : IsOpen U)
    (hChord : ∀ t ∈ T, (t, (if out then output else input).val (chordParameter t)) ∈ U)
    (hJ : ∀ p ∈ U, B.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2) :
    let v := stripMap (Strip.map (chordFlowStraightenedStrip hσ u))
    ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) Iₛ v S (s, t) (0, 1) =
        J₀ (v (s, t)) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) Iₛ v S (s, t) (1, 0)) := by
  let v := stripMap (Strip.map (chordFlowStraightenedStrip hσ u))
  apply chordFlowStraightened_tail_cr_closed hσ u out
  obtain ⟨R, _, htail⟩ := u.exists_end_structure_eq_on_chordGraph out isCompact_Icc hU hChord J₀ hJ
  have hmem : ∀ᶠ s : ℝ in F out, (if out then s ≤ -R else R ≤ s) := by
    cases out
    · exact eventually_ge_atTop R
    · exact eventually_le_atBot (-R)
  filter_upwards [hmem] with s hs t ht w
  have hpoint : chordFlow B 0 t (v (s, t)) = stripMap u.map (s, t) := by
    change chordFlow B 0 t (stripMap (chordFlowStraightenedMap (hσ).isNondegenerate u) (s, t)) = _
    rw [stripMap_chordFlowStraightenedMap (hσ).isNondegenerate u (show (s, t) ∈ closedStrip from ht),
      chordFlow_trans B (hσ).isNondegenerate, chordFlow_self]
  apply chordFlowPulledStructure_eq_round_at_height B a hB t (v (s, t)) _ w
  rw [hpoint]
  exact htail s t ht hs

end Height

end JainFirst.Floer.V4
