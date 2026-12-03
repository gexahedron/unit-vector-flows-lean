module

public import JainFirst.Native.CompactDiscTrinePhysical
import all JainFirst.Native.CompactDiscTrineMarked
import all JainFirst.Native.CompactDiscTrineNonlinearCore
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.DiscSobolev

/-!
# The native sliced zero set charts the actual marked-disc quotient

The exact marked-value inverse identifies a neighbourhood in the native
nonlinear zero set with an open subset of the actual one-marked conformal
quotient. Every represented orbit has a smooth physical representative whose
closed-source map is the native Sobolev representative. The construction uses
evaluation and physical reconstruction, without choosing source normalizations
continuously.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.Native.BlockG2
open JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

private local instance compactTrineQuotientModule : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance compactTrineQuotientNormedSpace : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

private theorem exists_openPartialHomeomorph_of_openSets
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    [Nonempty A] (H : A ≃ₜ B) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = A ∧ e.target = B ∧ ∀ x : A, e x.val = (H x).val := by
  classical
  let : Nonempty B := ⟨H (Classical.arbitrary A)⟩
  let : Nonempty Y := ⟨(Classical.arbitrary B).val⟩
  let j : OpenPartialHomeomorph B Y :=
    hB.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let eA := H.toOpenPartialHomeomorph.trans j
  let e := eA.lift_openEmbedding hA.isOpenEmbedding_subtypeVal
  have hS : eA.source = univ := by
    simp only [eA, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source,
      j, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have hT : eA.target = B := by
    simp only [eA, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
      j, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe]
  refine ⟨e, ?_, hT, ?_⟩
  · change Subtype.val '' eA.source = A
    rw [hS, image_univ, Subtype.range_coe]
  · intro x
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
  (planes : ℂ → Submodule ℝ TrineComplexCoordinates)
  (hplanes : ∀ w : Circle, planes w = triangleTangentPlanesOf (triangleFactorRotation i) w)

/-- The native nonlinear zero set on the marked source slice is an actual
local chart of the conformal quotient in its existing map-and-mark topology.
Each chart value has a smooth physical representative in the exact relative
class, with mark one and the literal native closed-disc representative. -/
theorem exists_compactTrineNativeQuotientChart :
    ∃ (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)))
      (U : Set (CompactDiscW1p (p := (q : ℝ≥0∞)) planes))
      (chart : OpenPartialHomeomorph
        {x : (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker //
          compactTrineNonlinearResidual hq i planes e x.val = 0}
        (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))),
      e 0 = triangleBoundaryDisc hq i ∧ IsOpen U ∧ 0 ∈ U ∧
      U ⊆ e.source ∧
      chart.source = {x | x.val.val ∈ U} ∧
      (Quotient.mk _ (triangleRotatedReference i g)) ∈ chart.target ∧
      ∀ x : (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker,
        x.val ∈ U → ∀ hx : compactTrineNonlinearResidual hq i planes e x.val = 0,
        ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
          (u.mark 0 : ℂ) = 1 ∧
          (∀ z : closedDisc,
            u.map.val z = (trineRotatedAffineChart i g).symm (representativeL hq (e x.val).val z) ∧
            trineRotatedAffineChart i g (u.map.val z) = representativeL hq (e x.val).val z) ∧
          chart ⟨x, hx⟩ = Quotient.mk _ u := by
  classical
  obtain ⟨e, U₀, V₀, branch, hb, hU₀, hU₀0, hV₀, haV₀, hba,
      hbOn, _, hsource, hvalues, huniq⟩ :=
    exists_compactTrineLiteralMarkedBranch hq i planes hplanes
  let W := CompactDiscW1p (p := (q : ℝ≥0∞)) planes
  let S := (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker
  let Q := DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)
  let ψ := trineRotatedAffineChart i g
  let a := triangleDiscCoordinates i 1
  let mark : S → TrineComplexCoordinates :=
    fun x ↦ representativeL hq (e x.val).val (circleInclusion 1)
  have h0 : (0 : W) ∈ e.source := by
    simpa only [ZeroMemClass.coe_zero] using hsource 0 hU₀0
  obtain ⟨U₁, hU₁, hU₁0, _, hphysical⟩ :=
    exists_compactTrinePhysicalZeroNeighbourhood hq i g planes e h0 hb
  have hm0 : mark 0 = a := by
    change representativeL hq (e 0).val (circleInclusion 1) = _
    rw [hb]
    exact representativeL_triangleDiscSobolev hq i (circleInclusion 1)
  have hmC : ContinuousOn mark U₀ := by
    let R := (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp
      (representativeL (E := TrineComplexCoordinates) hq)
    exact R.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn hsource))
  let V := V₀ ∩ (fun p ↦ (branch p).val) ⁻¹' U₁
  have hV : IsOpen V :=
    (continuous_subtype_val.comp_continuousOn hbOn.continuousOn).isOpen_inter_preimage hV₀ hU₁
  have haV : a ∈ V := by
    refine ⟨haV₀, ?_⟩
    change (branch a).val ∈ U₁
    rw [hba]
    exact hU₁0
  let U := (U₀ ∩ Subtype.val ⁻¹' U₁) ∩ mark ⁻¹' V
  have hU : IsOpen U :=
    (hmC.mono inter_subset_left).isOpen_inter_preimage
      (hU₀.inter (hU₁.preimage continuous_subtype_val)) hV
  have hU0 : (0 : S) ∈ U := by
    refine ⟨⟨hU₀0, hU₁0⟩, ?_⟩
    change mark 0 ∈ V
    rwa [hm0]
  have hbranch (p : TrineComplexCoordinates) (hp : p ∈ V)
      (hpL : p ∈ triangleChartLagrangian i) :
      branch p ∈ U ∧ dbarL (e (branch p).val).val = 0 ∧ mark (branch p) = p := by
    have hv := hvalues p hp.1 hpL
    refine ⟨⟨⟨hv.1, hp.2⟩, ?_⟩, hv.2⟩
    change mark (branch p) ∈ V
    rwa [show mark (branch p) = p from hv.2.2]
  have ht (p : TrineComplexCoordinates) : p ∈ ψ.target := by
    simp only [ψ, trineRotatedAffineChart_target, mem_univ]
  have hψC : Continuous ψ.symm := continuousOn_univ.1 (by
    simpa only [show ψ.symm.source = ψ.target from rfl, ψ, trineRotatedAffineChart_target] using
      ψ.symm.contMDiffOn.continuousOn)
  let point (x : S) : triangle :=
    ⟨ψ.symm (mark x), (trineRotatedAffineChart_symm_mem_triangle i g (mark x)).2
      ((e x.val).property 1)⟩
  let Z := {x : S // compactTrineNonlinearResidual hq i planes e x.val = 0}
  let A : Set Z := {x | x.val ∈ U}
  let B : Set Q := {v | (DiscModuli.eval 0 v).val ∈ ψ.source ∧
      ψ (DiscModuli.eval 0 v).val ∈ V}
  have hA : IsOpen A := hU.preimage continuous_subtype_val
  have hEval : Continuous (fun v : Q ↦ (DiscModuli.eval 0 v).val) :=
    continuous_subtype_val.comp
      (continuous_discModuli_eval triangleProductStructure (trineDiagonalBasis i) 0)
  have hB : IsOpen B :=
    (ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source hV).preimage hEval
  let F : A → B := fun x ↦
    ⟨(triangleClassEvaluationHomeomorph i).symm (point x.val.val), by
      have he := (triangleClassEvaluationHomeomorph i).apply_symm_apply (point x.val.val)
      change DiscModuli.eval 0 ((triangleClassEvaluationHomeomorph i).symm (point x.val.val)) =
        point x.val.val at he
      change (DiscModuli.eval 0 _).val ∈ ψ.source ∧ ψ (DiscModuli.eval 0 _).val ∈ V
      rw [he]
      exact ⟨ψ.map_target (ht _), (ψ.right_inv (ht _)).symm ▸ x.property.2⟩⟩
  have hF (x : A) : DiscModuli.eval 0 (F x).val = point x.val.val :=
    (triangleClassEvaluationHomeomorph i).apply_symm_apply _
  have hcoord (v : B) : ψ (DiscModuli.eval 0 v.val).val ∈ triangleChartLagrangian i := by
    apply (trineRotatedAffineChart_symm_mem_triangle i g _).1
    exact (ψ.left_inv v.property.1).symm ▸ (DiscModuli.eval 0 v.val).property
  let G : B → A := fun v ↦
    ⟨⟨branch (ψ (DiscModuli.eval 0 v.val).val),
      (compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).2
        (hbranch _ v.property.2 (hcoord v)).2.1⟩,
      (hbranch _ v.property.2 (hcoord v)).1⟩
  have hGF (x : A) : G (F x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    change branch (ψ (DiscModuli.eval 0 (F x).val).val) = x.val.val
    rw [hF]
    change branch (ψ (ψ.symm (mark x.val.val))) = x.val.val
    refine (congrArg branch (ψ.right_inv (ht (mark x.val.val)))).trans ?_
    exact ((huniq _ x.property.2.1 ((e x.val.val.val).property 1)
      x.val.val x.property.1.1).1
        ⟨(compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).1 x.val.property, rfl⟩).symm
  have hFG (v : B) : F (G v) = v := by
    apply Subtype.ext
    apply (triangleClassEvaluation_bijective i).1
    rw [hF]
    apply Subtype.ext
    change ψ.symm (mark (branch (ψ (DiscModuli.eval 0 v.val).val))) =
      (DiscModuli.eval 0 v.val).val
    rw [(hbranch _ v.property.2 (hcoord v)).2.2]
    exact ψ.left_inv v.property.1
  have hFC : Continuous F := by
    have hmA : Continuous (fun x : A ↦ mark x.val.val) :=
      hmC.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun x ↦ x.property.1.1)
    exact ((triangleClassEvaluationHomeomorph i).symm.continuous.comp
      ((hψC.comp hmA).subtype_mk _)).subtype_mk _
  have hGC : Continuous G := by
    have hc : Continuous (fun v : B ↦ ψ (DiscModuli.eval 0 v.val).val) :=
      ψ.contMDiffOn.continuousOn.comp_continuous (hEval.comp continuous_subtype_val)
        (fun v ↦ v.property.1)
    have hg : Continuous (fun v : B ↦ branch (ψ (DiscModuli.eval 0 v.val).val)) :=
      hbOn.continuousOn.comp_continuous hc (fun v ↦ v.property.2.1)
    exact (hg.subtype_mk _).subtype_mk _
  let H : A ≃ₜ B := ⟨⟨F, G, hGF, hFG⟩, hFC, hGC⟩
  have hz0 : compactTrineNonlinearResidual hq i planes e (0 : S).val = 0 := by
    apply (compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).2
    change dbarL (e 0).val = 0
    rw [hb]
    exact dbarL_triangleDiscSobolev i
  let : Nonempty A := ⟨⟨⟨0, hz0⟩, hU0⟩⟩
  obtain ⟨chart, hchartS, hchartT, hchart⟩ :=
    exists_openPartialHomeomorph_of_openSets A B hA hB H
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  let ambientU : Set W := O ∩ e.source
  have hUslice (x : S) : x.val ∈ ambientU ↔ x ∈ U := by
    have hx : x.val ∈ O ↔ x ∈ U := Set.ext_iff.1 hOU x
    exact ⟨fun h ↦ hx.1 h.1, fun h ↦ ⟨hx.2 h, hsource x h.1.1⟩⟩
  have hUambient0 : (0 : W) ∈ ambientU := (hUslice 0).2 hU0
  refine ⟨e, ambientU, chart, hb, hO.inter e.open_source, hUambient0,
    inter_subset_right, ?_, ?_, ?_⟩
  · rw [hchartS]
    ext x
    exact (hUslice x.val).symm
  · rw [hchartT]
    have hmark : ((triangleRotatedReference i g).mark 0 : ℂ) = 1 :=
      triangleRotatedReference_mark i _
    have hev : (DiscModuli.eval 0 (Quotient.mk _ (triangleRotatedReference i g))).val =
        (triangleRotatedReference i g).map.val 1 := by
      change (triangleRotatedReference i g).map.val ((triangleRotatedReference i g).mark 0) = _
      rw [hmark]
    change (DiscModuli.eval 0 _).val ∈ ψ.source ∧ ψ (DiscModuli.eval 0 _).val ∈ V
    rw [hev, triangleRotatedReference_apply]
    exact ⟨rotatedModel_mem_trineRotatedAffineChart i g 1,
      (trineRotatedAffineChart_rotatedModel i g 1).symm ▸ haV⟩
  · intro x hx hz
    have hxU := (hUslice x).1 hx
    obtain ⟨u, hum, hu⟩ := hphysical x.val hxU.1.2
      ((compactTrineNonlinearResidual_eq_zero_iff hq i planes e _).1 hz)
    refine ⟨u, hum, hu, ?_⟩
    rw [hchart ⟨⟨x, hz⟩, hxU⟩]
    apply (triangleClassEvaluation_bijective i).1
    change DiscModuli.eval 0 (F ⟨⟨x, hz⟩, hxU⟩).val = u.map.val.eval (u.mark 0)
    rw [hF]
    apply Subtype.ext
    change ψ.symm (mark x) = u.map.val (u.mark 0)
    rw [hum]
    exact (hu (circleInclusion 1)).1.symm

/-- Every actual one-marked disc orbit in a minimal diagonal class is covered
by a native nonlinear zero-set chart. The target rotation and all physical
representatives are obtained from the existing geometric classification. -/
theorem exists_compactTrineNativeQuotientChart_at
    (v : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :
    ∃ (g : TriangleRotationGroup)
      (e : OpenPartialHomeomorph (CompactDiscW1p (p := (q : ℝ≥0∞)) planes)
        (boundaryMapSet hq (triangleChartLagrangian i)))
      (U : Set (CompactDiscW1p (p := (q : ℝ≥0∞)) planes))
      (chart : OpenPartialHomeomorph
        {x : (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker //
          compactTrineNonlinearResidual hq i planes e x.val = 0}
        (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))),
      (Quotient.mk _ (triangleRotatedReference i g)) = v ∧
      e 0 = triangleBoundaryDisc hq i ∧ IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
      chart.source = {x | x.val.val ∈ U} ∧ v ∈ chart.target ∧
      ∀ x : (compactTrineSlice (triangleFactorRotation i) hq planes hplanes).ker,
        x.val ∈ U → ∀ hx : compactTrineNonlinearResidual hq i planes e x.val = 0,
        ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
          (u.mark 0 : ℂ) = 1 ∧
          (∀ z : closedDisc,
            u.map.val z = (trineRotatedAffineChart i g).symm (representativeL hq (e x.val).val z) ∧
            trineRotatedAffineChart i g (u.map.val z) = representativeL hq (e x.val).val z) ∧
          chart ⟨x, hx⟩ = Quotient.mk _ u := by
  obtain ⟨g, hg, _⟩ := exists_triangleRotatedReference i (DiscModuli.eval 0 v) ⟨v, rfl⟩
  obtain ⟨e, U, chart, hb, hU, hU0, hsource, hchartS, hchartT, hphysical⟩ :=
    exists_compactTrineNativeQuotientChart hq i g planes hplanes
  change (Quotient.mk _ (triangleRotatedReference i g) :
    DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) = v at hg
  exact ⟨g, e, U, chart, hg, hb, hU, hU0, hsource, hchartS, hg ▸ hchartT, hphysical⟩

end JainFirst.NativeInterface.V2
