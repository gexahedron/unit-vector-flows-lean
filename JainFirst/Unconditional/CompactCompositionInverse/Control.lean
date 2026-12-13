module

public import JainFirst.Unconditional.CompactCompositionInverse.Undo
import all JainFirst.Analysis.SpatialChartMixedDifferential
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Bounds for the two fibre matrices, their strip derivatives and the derivative of the inverse with respect to the displacement. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Controlled (Φ : Point × E → E) (Ω : Set Point) (B : ℝ) : Prop :=
  let G := fun z ↦ chartFibreFDeriv Φ z 0
  let H := fun z ↦ (G z).inverse
  ContDiffOn ℝ ∞ G (Ω ∩ Floer.closedStrip) ∧ ContDiffOn ℝ ∞ H (Ω ∩ Floer.closedStrip) ∧
  ∀ z ∈ Ω ∩ Floer.openStrip,
    ‖G z‖ ≤ B ∧ ‖fderiv ℝ G z‖ ≤ B ∧ ‖H z‖ ≤ B ∧ ‖fderiv ℝ H z‖ ≤ B ∧
    ‖fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0‖ ≤ B

private theorem matrix_bound {K : Set F} (hK : IsCompact K)
    (G : F × E → Endo) (hG : ∀ f ∈ K, ContDiffAt ℝ ∞ G (f,0))
    (L : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ f ∈ K, ‖G (f,0)‖ ≤ B ∧
      ‖fderiv ℝ (fun q ↦ G (q,0)) f‖ * L ≤ B ∧ ‖fderiv ℝ (fun x ↦ G (f,x)) 0‖ ≤ B := by
  let U := fun f : F ↦ (f,(0 : E))
  let V := fun f ↦ G (U f)
  let W := fun f ↦ (fderiv ℝ G (U f)).comp (ContinuousLinearMap.inr ℝ F E)
  have hc : ContDiff ℝ ∞ U := contDiff_id.prodMk contDiff_const
  have hd (f : F) (hf : f ∈ K) : ContDiffAt ℝ ∞ V f :=
    (hG _ hf).comp f hc.contDiffAt
  have hs : ContinuousOn (fun f ↦ max ‖V f‖ (max (‖fderiv ℝ V f‖ * L) ‖W f‖)) K := by
    intro f hf
    have hV := hd f hf
    have hW : ContinuousAt W f :=
      (((hG f hf).fderiv_right (m := ∞) (by simp)).continuousAt.comp (x := f) (f := U)
        hc.continuous.continuousAt).clm_comp continuousAt_const
    have hj : ContinuousAt (fun x ↦ ‖fderiv ℝ V x‖ * L) f :=
      ((hV.fderiv_right (m := ∞) (by simp)).continuousAt.norm.mul continuousAt_const)
    have hn : ContinuousAt (fun x ↦ ‖W x‖) f := ContinuousAt.norm (f := W) hW
    exact (hV.continuousAt.norm.sup (hj.sup hn)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hs
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro f hf
  have hb := hB f hf
  rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))] at hb
  have h := max_le_iff.mp (hb.trans (le_max_left B 0))
  have he : fderiv ℝ (fun x ↦ G (f,x)) 0 = W f :=
    chartFibreFDeriv_eq_comp_inr ((hG f hf).differentiableAt (by simp))
  rw [he]
  exact ⟨h.1,max_le_iff.mp h.2⟩

theorem control_from_compact {K : Set F} (hK : IsCompact K)
    (R : F × E → E) (hR : ∀ f ∈ K, ContDiffAt ℝ ∞ R (f,0) ∧ (chartFibreFDeriv R f 0).IsInvertible)
    (L : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ (Ω : Set Point), IsOpen Ω →
      ∀ (χ : Point → F), ContDiffOn ℝ ∞ χ Floer.closedStrip →
      (∀ z ∈ Ω ∩ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ L) →
      MapsTo χ (Ω ∩ Floer.closedStrip) K →
      ∀ Φ : Point × E → E, (∀ z ∈ Ω ∩ Floer.closedStrip,
        (fun x ↦ Φ (z,x)) =ᶠ[𝓝 0] fun x ↦ R (χ z,x)) → Controlled Φ Ω B := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let G := fun p : F × E ↦ chartFibreFDeriv R p.1 p.2
  let H := fun p ↦ (G p).inverse
  have hg (f : F) (hf : f ∈ K) : ContDiffAt ℝ ∞ G (f,0) := by
    have h := (hR f hf).1
    have hd := (h.fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ F E))
    exact hd.congr_of_eventuallyEq (((h.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)).mono fun _ hp ↦
      chartFibreFDeriv_eq_comp_inr (hp.differentiableAt (by simp)))
  have hh (f : F) (hf : f ∈ K) : ContDiffAt ℝ ∞ H (f,0) :=
    (hg f hf).clm_inverse (hR _ hf).2
  obtain ⟨C,hC,hc⟩ := matrix_bound hK G hg L
  obtain ⟨D,hD,hd⟩ := matrix_bound hK H hh L
  let B := max C D
  refine ⟨B,hC.trans (le_max_left _ _),?_⟩
  intro Ω ho χ hχ hL hm Φ h
  let U := Ω ∩ Floer.closedStrip
  let G' := fun z ↦ chartFibreFDeriv Φ z 0
  let H' := fun z ↦ (G' z).inverse
  have he (z) (hz : z ∈ U) : G' z = G (χ z,0) := (h z hz).fderiv_eq
  have he' (z) (hz : z ∈ U) : H' z = H (χ z,0) := congrArg ContinuousLinearMap.inverse (he z hz)
  have hj : ContDiffOn ℝ ∞ (fun z ↦ (χ z,(0:E))) U :=
    (hχ.mono inter_subset_right).prodMk contDiffOn_const
  have hG : ContDiffOn ℝ ∞ G' U := by
    apply ContDiffOn.congr _ he
    exact fun z hz ↦ (hg (χ z) (hm hz)).comp_contDiffWithinAt (g := G) (f := fun z ↦ (χ z,(0:E))) z (hj _ hz)
  have hH : ContDiffOn ℝ ∞ H' U := by
    apply ContDiffOn.congr _ he'
    exact fun z hz ↦ (hh (χ z) (hm hz)).comp_contDiffWithinAt (g := H) (f := fun z ↦ (χ z,(0:E))) z (hj _ hz)
  refine ⟨hG,hH,?_⟩
  intro z hz
  have hN : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2)
      (fun _ hx ↦ Ioo_subset_Icc_self hx)
  have hU : U ∈ 𝓝 z := inter_mem (ho.mem_nhds hz.1) hN
  have hz' : z ∈ U := mem_of_mem_nhds hU
  have hk := hm hz'
  have step (M : F × E → Endo) (A : Point → Endo) (ha : ∀ z ∈ U, A z = M (χ z,0))
      (hs : ContDiffAt ℝ ∞ M (χ z,0))
      (hb : ‖fderiv ℝ (fun q ↦ M (q,0)) (χ z)‖ * L ≤ B) :
      ‖fderiv ℝ A z‖ ≤ B := by
    have hf : A =ᶠ[𝓝 z] (fun f ↦ M (f,0)) ∘ χ := Filter.eventually_of_mem hU fun w hw ↦ ha w hw
    have ht : DifferentiableAt ℝ (fun f ↦ M (f,0)) (χ z) :=
      (hs.comp (f := fun a : F ↦ (a,(0:E))) (χ z) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    rw [hf.fderiv_eq,fderiv_comp _ ht ((hχ.contDiffAt hN).differentiableAt (by simp))]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hL _ hz) (norm_nonneg _)).trans hb)
  have hx : (fun x ↦ (chartFibreFDeriv Φ z x).inverse) =ᶠ[𝓝 (0 : E)] fun x ↦ H (χ z,x) :=
    (eventually_eventually_nhds.2 (h z hz')).mono fun x heq ↦
      congrArg ContinuousLinearMap.inverse (Filter.EventuallyEq.fderiv_eq heq)
  have hc' : C ≤ B := le_max_left _ _
  have hd' : D ≤ B := le_max_right _ _
  change ‖G' z‖ ≤ B ∧ ‖fderiv ℝ G' z‖ ≤ B ∧ ‖H' z‖ ≤ B ∧ ‖fderiv ℝ H' z‖ ≤ B ∧ _
  rw [he z hz',he' z hz',hx.fderiv_eq]
  exact ⟨(hc _ hk).1.trans hc',step G G' he (hg _ hk) ((hc _ hk).2.1.trans hc'),
    (hd _ hk).1.trans hd',step H H' he' (hh _ hk) ((hd _ hk).2.1.trans hd'),
    (hd _ hk).2.2.trans hd'⟩

end JainFirst.Unconditional.CompactCompositionInverse
