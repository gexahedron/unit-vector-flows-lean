module

public import JainFirst.Native.CompactDiscTrineMarked
public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiscWeakClosedRegularity
public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Native.CompactDiscTrineNonlinearCore
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.DiscSobolev

/-!
# Physical reconstruction of the native minimal-disc zero set

Every zero of the native nonlinear equation gives a smooth physical disc,
with exactly the closed-disc representative of its Sobolev boundary map.
Near the reference native coordinate its full relative class is the prescribed
minimal diagonal class. No continuity of a source-normalization choice is used.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.Native.BlockG2
open JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

private local instance compactTrinePhysicalModule : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance compactTrinePhysicalNormedSpace : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

private theorem eventually_rotatedInverseAffine_close
    {T : Type*} [NormedAddCommGroup T] (i : Fin 3) (g : TriangleRotationGroup)
    {c : T → C(closedDisc, TrineComplexCoordinates)}
    {c₀ : C(closedDisc, TrineComplexCoordinates)}
    (hc : Tendsto c (𝓝 0) (𝓝 c₀)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, ∀ z : closedDisc,
      dist ((trineRotatedAffineChart i g).symm (c t z))
        ((trineRotatedAffineChart i g).symm (c₀ z)) < ε := by
  let ψ := trineRotatedAffineChart i g
  have hψ : Continuous ψ.symm := continuousOn_univ.1 (by
    simpa only [show ψ.symm.source = ψ.target from rfl, ψ,
      trineRotatedAffineChart_target] using ψ.symm.contMDiffOn.continuousOn)
  let R := ‖c₀‖ + 1
  have hU := (isCompact_closedBall (0 : TrineComplexCoordinates) R).uniformContinuousOn_of_continuous
    hψ.continuousOn
  obtain ⟨δ, hδ, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  filter_upwards [Metric.tendsto_nhds.1 hc (min δ 1) (lt_min hδ one_pos)] with t ht z
  have hz := ContinuousMap.dist_apply_le_dist (f := c t) (g := c₀) z
  have hz₀ : ‖c₀ z‖ ≤ ‖c₀‖ := c₀.norm_coe_le_norm z
  have hz₁ : ‖c t z‖ ≤ R := by
    calc
      ‖c t z‖ = ‖(c t z - c₀ z) + c₀ z‖ := by rw [sub_add_cancel]
      _ ≤ ‖c t z - c₀ z‖ + ‖c₀ z‖ := norm_add_le _ _
      _ ≤ R := by
        rw [← dist_eq_norm]
        have hd : dist (c t z) (c₀ z) ≤ 1 :=
          hz.trans (ht.trans_le (min_le_right _ _)).le
        simpa only [R, add_comm] using add_le_add hd hz₀
  apply hδ₂ _ (mem_closedBall_zero_iff.2 hz₁) _
    (mem_closedBall_zero_iff.2 (hz₀.trans (by simp [R])))
  exact hz.trans_lt (ht.trans_le (min_le_left _ _))

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)

/-- A zero of the actual weak trine equation reconstructs a smooth physical
round-product disc with the same representative on the entire closed source. -/
theorem exists_trinePhysicalDisc_of_boundaryZero
    (x : boundaryMapSet hq (triangleChartLagrangian i)) (hx : dbarL x.val = 0) :
    ∃ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      ∀ z : closedDisc,
        u.val z = (trineRotatedAffineChart i g).symm (representativeL hq x.val z) ∧
        trineRotatedAffineChart i g (u.val z) = representativeL hq x.val z := by
  let ψ := trineRotatedAffineChart i g
  let Jc : ℝ × TrineComplexCoordinates →
      TrineComplexCoordinates →L[ℝ] TrineComplexCoordinates :=
    fun _ ↦ standardComplexEndomorphism
  have hJc : ContDiff ℝ 1 Jc := contDiff_const
  have hA₀ : ∀ y, discStructureCorrection Jc (0, y) = 0 :=
    discStructureCorrection_zero Jc (fun _ ↦ rfl)
  have hz : parametricDiscDbar hq (discStructureCorrection Jc)
      (discStructureCorrection_contDiff Jc hJc).continuous (0, x.val) = 0 := by
    rw [parametricDiscDbar_zero hq _ _ hA₀]
    exact hx
  obtain ⟨f, hf, hw⟩ := exists_weakClosedDisc_of_parametricCR_zero hq (0 : ℝ) x.val Jc hJc hz
  let u := ψ.symm ∘ f
  have ht (y : TrineComplexCoordinates) : y ∈ ψ.target := by
    simp only [ψ, trineRotatedAffineChart_target, mem_univ]
  have hu : MapsTo u closedDisc ψ.source := fun z _ ↦ ψ.map_target (ht (f z))
  have hb : MapsTo u discBoundary triangle := by
    intro z hz
    apply (trineRotatedAffineChart_symm_mem_triangle i g (f z)).2
    exact (hf ⟨z, sphere_subset_closedBall hz⟩) ▸ x.property (⟨z, hz⟩ : Circle)
  have hwp : IsWeakCauchyRiemannOn q closedDisc
      (fun _ ↦ triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph)
      (fun _ _ ↦ 0) (ψ ∘ u) := by
    have hJ : (fun (_ : ℂ) (y : TrineComplexCoordinates) ↦
        triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph y) =
        (fun _ y ↦ Jc (0, y)) := by
      funext z y
      exact trineRotatedAffineChart_productCoefficient i g y
    rw [hJ]
    exact hw.congr (fun z _ ↦ (ψ.right_inv (ht (f z))).symm)
  have hj : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext y
    simp [triangle]
  have hactual : ∃ v : HolomorphicDisc triangleModel triangle triangleProductStructure,
      v.val.toFun = u := by
    rw [← hj]
    exact exists_holomorphicDisc_of_chart_weakZero isLagrangianEmbedding_trineLevel
      triangleProductStructure_tames ψ (by exact_mod_cast hq) ENNReal.coe_ne_top hu
      (by rwa [hj]) hwp
  obtain ⟨v, hv⟩ := hactual
  refine ⟨v, fun z ↦ ?_⟩
  have he : v.val z = ψ.symm (representativeL hq x.val z) := by
    rw [hv]
    exact congrArg (fun y ↦ ψ.symm y) (hf z).symm
  refine ⟨he, ?_⟩
  rw [he]
  exact ψ.right_inv (ht _)

variable (planes : ℂ → Submodule ℝ TrineComplexCoordinates)

/-- Every zero in one open neighbourhood of the native base coordinate
represents an actual smooth one-marked disc in the exact diagonal class.
The physical map agrees on the whole closed source with the nonlinear
Sobolev representative, and its mark is literally one. -/
theorem exists_compactTrinePhysicalZeroNeighbourhood
    (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (h0 : 0 ∈ e.source) (hb : e 0 = triangleBoundaryDisc hq i) :
    ∃ U : Set (CompactDiscW1p (p := (q : ℝ≥0∞)) planes),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
      ∀ x ∈ U, dbarL (e x).val = 0 →
        ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
          (u.mark 0 : ℂ) = 1 ∧
          ∀ z : closedDisc,
            u.map.val z = (trineRotatedAffineChart i g).symm (representativeL hq (e x).val z) ∧
            trineRotatedAffineChart i g (u.map.val z) = representativeL hq (e x).val z := by
  let W := CompactDiscW1p (p := (q : ℝ≥0∞)) planes
  let ψ := trineRotatedAffineChart i g
  let c (x : W) := representativeL hq (e x).val
  have hc : Tendsto c (𝓝 0) (𝓝 (c 0)) :=
    (representativeL hq).continuous.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.comp (e.continuousAt h0)).tendsto
  have hc₀ (z : closedDisc) : c 0 z = triangleDiscCoordinates i z := by
    change representativeL hq (e 0).val z = _
    rw [hb]
    exact representativeL_triangleDiscSobolev hq i z
  have hj : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext y
    simp [triangle]
  have hclass : ∃ ε > 0, ∀ (u v : Disc triangleModel triangle),
      (∀ z ∈ closedDisc, dist (u z) (v z) < ε) → u.relClass = v.relClass := by
    rw [← hj]
    exact Disc.exists_pos_relClass_eq_of_dist_lt isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  obtain ⟨ε, hε, hclass⟩ := hclass
  have hclose : ∀ᶠ x in 𝓝 (0 : W), ∀ z : closedDisc,
      dist (ψ.symm (c x z)) (ψ.symm (c 0 z)) < ε :=
    eventually_rotatedInverseAffine_close i g hc ε hε
  obtain ⟨U, hUsub, hU, hU₀⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem (e.open_source.mem_nhds h0) hclose)
  refine ⟨U, hU, hU₀, fun x hx ↦ (hUsub hx).1, ?_⟩
  intro x hx hz
  obtain ⟨v, hv⟩ := exists_trinePhysicalDisc_of_boundaryZero hq i g (e x) hz
  have hB : v.val.relClass = trineDiagonalBasis i := by
    rw [← (triangleRotatedReference i g).class_eq]
    apply hclass v.val (triangleRotatedReference i g).map.val
    intro z hz
    have hax : ψ.symm (c 0 ⟨z, hz⟩) = (triangleRotatedReference i g).map.val z := by
      rw [hc₀, ← trineRotatedAffineChart_rotatedModel i g z, ← triangleRotatedReference_apply i g z]
      exact ψ.left_inv (by
        rw [triangleRotatedReference_apply]
        exact rotatedModel_mem_trineRotatedAffineChart i g z)
    rw [(hv ⟨z, hz⟩).1, ← hax]
    exact (hUsub hx).2 ⟨z, hz⟩
  let u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
    ⟨v, hB, ⟨fun _ ↦ ⟨1, by simp [discBoundary]⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact ⟨u, rfl, hv⟩

end JainFirst.NativeInterface.V2
