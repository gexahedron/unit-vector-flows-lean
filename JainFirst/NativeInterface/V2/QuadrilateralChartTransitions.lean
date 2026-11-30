module

public import JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
public import JainFirst.NativeInterface.V2.NormalizedDomainChart
public import JainFirst.NativeInterface.V2.CommonOutputSewingSeparation
import all JainFirst.NativeInterface.V2.QuadrilateralEndpoint
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.TriangleGauge
import JainFirst.NativeInterface.V2.StableNormalizationSmooth

/-! Genuine coordinate changes between the positive charts on the normalized quadrilateral interval. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

private theorem contDiff_oneNodeParameter : ContDiff ℝ ∞ oneNodeParameter :=
  (contDiff_pi.mpr fun _ ↦ contDiff_id).prodMk contDiff_const

private theorem contDiffOn_normalizedScale : ContDiffOn ℝ ∞ normalizedScale positiveSource := by
  have hd := contDiff_secondInputSewingDilation.contDiffOn (s := positiveSource)
  exact hd.div (contDiffOn_const.add hd) fun u hu ↦ by
    have h := secondInputSewingDilation_pos u hu
    positivity

private theorem contDiffOn_reparam : ContDiffOn ℝ ∞ reparam positiveSource := by
  have he : ContDiffOn ℝ ∞ (fun u ↦ 1 - 4 * normalizedScale u) positiveSource :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_normalizedScale)
  have hl := he.log fun u hu ↦
    (show 0 < 1 - 4 * normalizedScale u by
      linarith [normalizedScale_lt u hu, maxNormalizedScale_lt_quarter]).ne'
  exact contDiff_oneNodeParameter.comp_contDiffOn hl.neg

private theorem contDiffOn_reparamInverse : ContDiffOn ℝ ∞ reparamInverse reparamTarget := by
  have hs := contDiff_scaleAt.contDiffOn (s := reparamTarget)
  have hd : ContDiffOn ℝ ∞ (fun u ↦ fromNormalizedScale (scaleAt u)) reparamTarget :=
    hs.div (contDiffOn_const.sub hs) fun u hu ↦ by
      have h := (reparamTarget_scale hu).2
      linarith [maxNormalizedScale_lt_quarter]
  have he : ContDiffOn ℝ ∞ (fun u ↦ 1 - sewingWeight * fromNormalizedScale (scaleAt u)) reparamTarget :=
    contDiffOn_const.sub (contDiffOn_const.mul hd)
  exact contDiff_oneNodeParameter.comp_contDiffOn
    (he.log fun _ hu ↦ (inverseLog_mem (reparamTarget_scale hu)).1.ne').neg

private theorem firstChart_angle (p : SewingParameters 1 0) (hp : SewingPositive p) :
    (oneNodeSewingChart p).val.angle 2 = boundaryCayleyAngle (movingMark (scaleAt p)) := by
  change (oneNodeParentDomain p).angle 2 = _
  rw [oneNodeParentDomain_pos p hp]
  rfl

private theorem reflect_angle (d : NormalizedDomain 3) :
    (reflectQuadrilateral d).val.angle 2 = 2 * Real.pi - d.val.angle 2 := rfl

private theorem contDiffOn_firstChart_angle :
    ContDiffOn ℝ ∞ (fun p ↦ (oneNodeSewingChart p).val.angle 2) {p | SewingPositive p} := by
  have hm : ContDiff ℝ ∞ movingMark := contDiff_const.add (contDiff_id.mul contDiff_const)
  exact ((contDiff_boundaryCayleyAngle.comp (hm.comp contDiff_scaleAt)).contDiffOn).congr
    fun p hp ↦ firstChart_angle p hp

private theorem contDiffOn_endpointChart_angle (s : Fin 2) :
    ContDiffOn ℝ ∞ (fun p ↦ (quadrilateralEndpointChart s p).val.angle 2) {p | SewingPositive p} := by
  fin_cases s
  · exact contDiffOn_firstChart_angle
  · have hc := contDiffOn_firstChart_angle.comp contDiffOn_reparam
      (fun _ hp ↦ (reparam_mem _ hp).1)
    exact (contDiffOn_const (c := 2 * Real.pi)).sub hc

private theorem interiorChart_symm_coordinate (d : NormalizedDomain 3) :
    ((normalizedInteriorChart 1).symm d).2 0 =
      Real.log ((d.val.angle 2 - 2 * Real.pi / 3) / (4 * Real.pi / 3 - d.val.angle 2)) := by
  change Real.log ((d.val.angle 2 - d.val.angle 1) / (d.val.angle 3 - d.val.angle 2)) = _
  have hlast : d.val.angle 3 = 4 * Real.pi / 3 := d.property.2.1
  rw [d.property.2.2 1 rfl, hlast]

private theorem interiorChart_angle_contDiff :
    ContDiff ℝ ∞ (fun p ↦ (normalizedInteriorChart 1 p).val.angle 2) := by
  simpa only [normalizedInteriorChart_apply, Function.comp_def] using
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).comp
      ((contDiff_normalizedDomain_angle 1).comp contDiff_snd)

private theorem contDiffOn_interiorChart_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (F : E → NormalizedDomain 3) (hF : ContDiffOn ℝ ∞ (fun x ↦ (F x).val.angle 2) S) :
    ContDiffOn ℝ ∞ (fun x ↦ (normalizedInteriorChart 1).symm (F x)) S := by
  apply ContDiffOn.prodMk
  · exact contDiffOn_pi.mpr fun i ↦ Fin.elim0 i
  · apply contDiffOn_pi.mpr
    intro i
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    have hgap (x : E) := normalizedQuadrilateral_angle_two (F x)
    have hn := hF.sub (contDiffOn_const (c := 2 * Real.pi / 3))
    have hd := (contDiffOn_const (c := 4 * Real.pi / 3)).sub hF
    have hq := hn.div hd fun x _ ↦ (sub_pos.mpr (hgap x).2).ne'
    exact (hq.log fun x _ ↦ (div_pos (sub_pos.mpr (hgap x).1) (sub_pos.mpr (hgap x).2)).ne').congr
      fun x _ ↦ interiorChart_symm_coordinate (F x)

private theorem contDiffOn_recoverScale
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (F : E → NormalizedDomain 3) (hF : ContDiffOn ℝ ∞ (fun x ↦ (F x).val.angle 2) S) :
    ContDiffOn ℝ ∞ (fun x ↦ recoverScale (F x)) S := by
  have hq : ContDiffOn ℝ ∞ (fun x ↦ boundaryCayleyCoordinate ((F x).val.angle 2)) S := by
    have ht := hF.div_const 2
    exact (Real.contDiff_cos.comp_contDiffOn ht).neg.div
      (Real.contDiff_sin.comp_contDiffOn ht) fun x _ ↦
        (sin_half_pos (normalized_angle_two_mem (F x))).ne'
  exact (hq.sub contDiffOn_const).div_const separation

private theorem contDiffOn_firstChart_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (F : E → NormalizedDomain 3) (hF : ContDiffOn ℝ ∞ (fun x ↦ (F x).val.angle 2) S)
    (hT : MapsTo F S oneNodeSewingChart.target) :
    ContDiffOn ℝ ∞ (fun x ↦ oneNodeSewingChart.symm (F x)) S := by
  have h := contDiffOn_recoverScale F hF
  have hl := (contDiffOn_const (c := (1 : ℝ))).sub ((contDiffOn_const (c := (4 : ℝ))).mul h)
  exact contDiff_oneNodeParameter.comp_contDiffOn
    (hl.log fun x hx ↦ (show 0 < 1 - 4 * recoverScale (F x) by
      linarith [recoverScale_lt (hT hx)]).ne').neg

private theorem secondChart_target_to_first {d : NormalizedDomain 3}
    (hd : d ∈ secondInputSewingChart.target) :
    reflectQuadrilateral d ∈ oneNodeSewingChart.target ∧
      oneNodeSewingChart.symm (reflectQuadrilateral d) ∈ reparamTarget := by
  let u := secondInputSewingChart.symm d
  have hp : SewingPositive u := by
    have hu := secondInputSewingChart.map_target hd
    rwa [secondInputSewingChart_source] at hu
  have he : reflectQuadrilateral d = oneNodeSewingChart (reparam u) := by
    have h := secondInputSewingChart.right_inv hd
    change reflectQuadrilateral (oneNodeSewingChart (reparam u)) = d at h
    rw [← h, reflectQuadrilateral_reflect]
  have ht : reparam u ∈ oneNodeSewingChart.source := (reparam_mem u hp).1
  rw [he, oneNodeSewingChart.left_inv ht]
  exact ⟨oneNodeSewingChart.map_source ht, reparam_mem u hp⟩

private theorem contDiffOn_endpointChart_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (s : Fin 2) (F : E → NormalizedDomain 3)
    (hF : ContDiffOn ℝ ∞ (fun x ↦ (F x).val.angle 2) S)
    (hT : MapsTo F S (quadrilateralEndpointChart s).target) :
    ContDiffOn ℝ ∞ (fun x ↦ (quadrilateralEndpointChart s).symm (F x)) S := by
  fin_cases s
  · exact contDiffOn_firstChart_symm F hF hT
  · have href : ContDiffOn ℝ ∞ (fun x ↦ (reflectQuadrilateral (F x)).val.angle 2) S :=
      ((contDiffOn_const (c := 2 * Real.pi)).sub hF).congr fun x _ ↦ reflect_angle (F x)
    have hc := contDiffOn_firstChart_symm (reflectQuadrilateral ∘ F) href
      (fun _ hx ↦ (secondChart_target_to_first (hT hx)).1)
    exact contDiffOn_reparamInverse.comp hc (fun _ hx ↦ (secondChart_target_to_first (hT hx)).2)

/-- The actual endpoint-to-interior coordinate change, on its common normalized domains. -/
def quadrilateralInteriorTransition (s : Fin 2) :
    OpenPartialHomeomorph (SewingParameters 1 0) (SewingParameters 0 1) :=
  (quadrilateralEndpointChart s).trans (normalizedInteriorChart 1).symm

theorem quadrilateralInteriorTransition_source (s : Fin 2) :
    (quadrilateralInteriorTransition s).source = {p | SewingPositive p} := by
  rw [quadrilateralInteriorTransition, OpenPartialHomeomorph.trans_source, quadrilateralEndpointChart_source]
  ext p
  simp [normalizedInteriorChart_target]

theorem quadrilateralInteriorTransition_contDiffOn (s : Fin 2) :
    ContDiffOn ℝ ∞ (quadrilateralInteriorTransition s) (quadrilateralInteriorTransition s).source := by
  rw [quadrilateralInteriorTransition_source]
  exact contDiffOn_interiorChart_symm (quadrilateralEndpointChart s) (contDiffOn_endpointChart_angle s)

theorem quadrilateralInteriorTransition_symm_contDiffOn (s : Fin 2) :
    ContDiffOn ℝ ∞ (quadrilateralInteriorTransition s).symm (quadrilateralInteriorTransition s).target := by
  apply contDiffOn_endpointChart_symm s (normalizedInteriorChart 1) interiorChart_angle_contDiff.contDiffOn
  intro p hp
  have ht := hp
  rw [quadrilateralInteriorTransition, OpenPartialHomeomorph.trans_target] at ht
  exact ht.2

theorem quadrilateralInteriorTransition_apply_of_equal (s : Fin 2) {p : SewingParameters 1 0}
    {u : SewingParameters 0 1} (hp : SewingPositive p)
    (h : quadrilateralEndpointChart s p = normalizedInteriorChart 1 u) :
    quadrilateralInteriorTransition s p = u ∧ (quadrilateralInteriorTransition s).symm u = p := by
  have hu : u ∈ (normalizedInteriorChart 1).source := by
    rw [normalizedInteriorChart_source]
    exact fun i ↦ Fin.elim0 i
  have h' : quadrilateralInteriorTransition s p = u := by
    change (normalizedInteriorChart 1).symm (quadrilateralEndpointChart s p) = u
    rw [h, (normalizedInteriorChart 1).left_inv hu]
  refine ⟨h', ?_⟩
  rw [← h']
  apply (quadrilateralInteriorTransition s).left_inv
  rwa [quadrilateralInteriorTransition_source]

end JainFirst.NativeInterface.V2
