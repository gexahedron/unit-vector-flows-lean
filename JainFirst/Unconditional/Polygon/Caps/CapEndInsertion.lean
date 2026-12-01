module

public import JainFirst.NativeInterface.PolygonEndLpInsertion
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
public import JainFirst.Floer.V4.PolygonCharts.AffineEndInverse
import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-!
# Insertion into a polygon completion through an abstract end inverse

(Seidel, *Fukaya categories and Picard–Lefschetz theory*, (8.15)–(8.18): the weighted spaces on a
surface with strip-like ends.)

`JainFirst.NativeInterface.PolygonEndLocalization.writeEndW1p` inserts a strip field into the weighted
polygon completion through the inverse chart `R.chartCoordinate i` of an affine end
(`R : AffineEndRadii d hn`, which needs `1 ≤ n`). Its proof uses only four properties of that
inverse. This module records them as `EndInverse a` for an arbitrary strip-like end `a` of an
arbitrary domain (including the once-punctured cap domains, `n = 0`) and repeats the construction
verbatim with the abstract inverse: `writeEndW1pInv`, `writeEndW1pInv_ae`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice
open JainFirst.Native.Slice.Block
  (stripFibreJetField stripFibreJetField_apply stripFibreJetField_stripJet
    memLp_top_stripFibreJetField_of_bound)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- **An inverse of a strip-like end** on the whole punctured surface: smooth at every surface point,
with values in the closed strip, inverting the end chart on the open end, and recovering every
surface point whose coordinate lies in the end's half strip. -/
structure EndInverse {n : ℕ} {d : Domain n} {i : Fin (n + 1)} (a : StripLikeEnd d i) where
  /-- The inverse coordinate. -/
  toFun : ℂ → ℝ × ℝ
  smooth : ∀ z ∈ d.surface, ContDiffAt ℝ ∞ toFun z
  strip : ∀ z ∈ d.surface, toFun z ∈ closedStrip
  inv : ∀ q ∈ endInterior i, toFun (a.toFun q) = q
  back : ∀ z ∈ d.surface, toFun z ∈ endHalfStrip (decide (i = 0)) → a.toFun (toFun z) = z

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)

variable (D : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (i : Fin (n+1)) (G : EndInverse (D.endChart i))

local notation "a" => (D.endChart i)
local notation "Γ" => (EndInverse.toFun G)
local notation "T" => endHalfStrip (decide (i=0))
local notation "U" => endInterior i
local notation "Env" => endImage (a)

private theorem inverseEnd_continuousOn : ContinuousOn (Γ) (Env) :=
  fun _ hz ↦ (G.smooth _
    (DiscBoundaryExpansion.openDisc_subset_surface d (endImage_subset_openDisc (a) hz))).continuousAt.continuousWithinAt

private theorem inverseEnd_eq {q : Point} (hq : q ∈ (U)) : (Γ) ((a).toFun q) = q :=
  G.inv q hq

private theorem end_inverse_eq {z : ℂ} (hz : z ∈ d.surface) (hq : (Γ) z ∈ (T)) :
    (a).toFun ((Γ) z) = z :=
  G.back z hz hq

private theorem insertedSection_zero (B : Point → W →L[ℝ] V) (ξ : Point → W)
    {r : ℝ} (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    {z : ℂ} (hz : signedEndLength i ((Γ) z) ≤ r) :
    d.surface.indicator (fun z ↦ B ((Γ) z) (ξ ((Γ) z))) z = 0 := by
  by_cases hs : z ∈ d.surface
  · rw [indicator_of_mem hs,hZero _ (G.strip _ hs) hz]
    exact zero_apply _
  · exact indicator_of_notMem hs _

private theorem surface_inv_signed (B : Point → W →L[ℝ] V) (ξ : Point → W)
    {r : ℝ} (hr : 0 < r)
    (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    {z : ℂ} (hz : z ∈ support (d.surface.indicator (fun z ↦ B ((Γ) z) (ξ ((Γ) z))))) :
    z ∈ d.surface ∧ (Γ) z ∈ (T) ∧ r < signedEndLength i ((Γ) z) := by
  have hs : z ∈ d.surface := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  have hdeep : r < signedEndLength i ((Γ) z) := lt_of_not_ge
    (fun hc ↦ hz (insertedSection_zero D i G B ξ hZero hc))
  exact ⟨hs,(mem_endHalfStrip_iff_signedEndLength i).2
    ⟨hr.le.trans hdeep.le,G.strip _ hs⟩,hdeep⟩

private theorem insertedSection_support (B : Point → W →L[ℝ] V)
    (ξ : Point → W) (hξK : HasCompactSupport ξ)
    {r : ℝ} (hr : 0 < r)
    (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧
      tsupport (d.surface.indicator (fun z ↦ B ((Γ) z) (ξ ((Γ) z)))) ⊆ K := by
  let C := tsupport ξ ∩ (T)
  have hClosed : IsClosed (T) := by
    have he : (T) = {q | 0 ≤ signedEndLength i q} ∩ closedStrip :=
      Set.ext (fun _ ↦ mem_endHalfStrip_iff_signedEndLength i)
    rw [he]
    exact (isClosed_le continuous_const (continuous_signedEndLength i)).inter
      (isClosed_Icc.preimage continuous_snd)
  have hCT : C ⊆ (T) := inter_subset_right
  have hCompact : IsCompact ((a).toFun '' C) :=
    (hξK.inter_right hClosed).image_of_continuousOn ((a).smooth.continuousOn.mono hCT)
  refine ⟨(a).toFun '' C,hCompact,image_subset_iff.2 ((a).mapsTo_surface.mono_left hCT),?_⟩
  apply closure_minimal ?_ hCompact.isClosed
  intro z hz
  obtain ⟨hs,hT,_⟩ := surface_inv_signed D i G B ξ hr hZero hz
  have hξ : ξ ((Γ) z) ≠ 0 := by
    intro h
    exact hz (by rw [indicator_of_mem hs,h,map_zero])
  exact ⟨(Γ) z,⟨subset_tsupport ξ hξ,hT⟩,end_inverse_eq D i G hs hT⟩

private theorem closedEnd_inverse_diff {q : Point} (hq : q ∈ (U)) :
    (fderiv ℝ (Γ) ((a).toFun q)).comp (fderiv ℝ (a).toFun q) =
      ContinuousLinearMap.id ℝ Point := by
  have hq' : q ∈ interior (T) := hq
  have hqa := ((a).smooth.differentiableOn (by simp)).differentiableAt
    (mem_interior_iff_mem_nhds.mp hq')
  have hΓ := (G.smooth _ ((a).mapsTo_surface (interior_subset hq'))).differentiableAt (by simp)
  have hD := (hΓ.hasFDerivAt.comp q hqa.hasFDerivAt).fderiv
  have hEq : (Γ) ∘ (a).toFun =ᶠ[𝓝 q] id := by
    filter_upwards [isOpen_interior.mem_nhds hq'] with w hw
    exact inverseEnd_eq D i G hw
  rw [hEq.fderiv_eq,fderiv_id] at hD
  exact hD.symm

private theorem insertedSection_weightedJet (hC : CylindricalOnEnds D S δ)
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
    {r : ℝ} (hr : 0 < r)
    (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    (ξ : Point → W) (hξ : ContDiffOn ℝ ∞ ξ closedStrip) {z : ℂ} (hz : z ∈ openDisc) :
    weightedJet S d (d.surface.indicator (fun w ↦ B ((Γ) w) (ξ ((Γ) w)))) z =
      (Env).indicator (fun w ↦ stripFibreJetField B ((Γ) w) (stripJet δ ξ ((Γ) w))) z := by
  let q := (Γ) z
  have hs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hSurf : d.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hΓ := G.smooth _ hs
  by_cases hEnv : z ∈ (Env)
  · obtain ⟨hq,he⟩ := endInterior_mem_of_endImage (a) (Γ) (fun _ h ↦ inverseEnd_eq D i G h) hEnv
    have hq' : q ∈ interior (T) := hq
    have hStrip : closedStrip ∈ 𝓝 ((Γ) z) := mem_of_superset (mem_interior_iff_mem_nhds.mp hq')
      (fun _ hw ↦ (mem_endHalfStrip_iff_signedEndLength i).1 hw |>.2)
    have hQ := ((hB.clm_apply hξ).differentiableOn (by simp)).differentiableAt hStrip
    have hD := (hQ.hasFDerivAt.comp z (hΓ.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ B ((Γ) w) (ξ ((Γ) w))) z = _ at hD
    have hEq : d.surface.indicator (fun w ↦ B ((Γ) w) (ξ ((Γ) w))) =ᶠ[𝓝 z]
        (fun w ↦ B ((Γ) w) (ξ ((Γ) w))) := by
      filter_upwards [hSurf] with w hw
      exact indicator_of_mem hw _
    have hInv := closedEnd_inverse_diff D i G hq
    change (fderiv ℝ (Γ) ((a).toFun q)).comp _ = _ at hInv
    rw [he] at hInv
    obtain ⟨h₁,h₂,_,hweight⟩ := hC i q hq'
    rw [he] at h₁ h₂ hweight
    have hT (v : Point) : fderiv ℝ (Γ) z (fderiv ℝ (a).toFun q v) = v :=
      DFunLike.congr_fun hInv v
    rw [indicator_of_mem hEnv,stripFibreJetField_stripJet B hB δ hξ (endInterior_subset_openStrip i hq)]
    simp only [weightedJet,stripJet,hEq.eq_of_nhds,hEq.fderiv_eq,
      fderivWithin_of_mem_nhds hSurf,fderivWithin_of_mem_nhds hStrip,hD,
      h₁,h₂,hweight,ContinuousLinearMap.comp_apply,hT]
    rfl
  · have hqS := G.strip _ hs
    have hsign : signedEndLength i q ≤ 0 := by
      by_contra! hpos
      have hqT := (mem_endHalfStrip_iff_signedEndLength i).2 ⟨hpos.le,hqS⟩
      have he : (a).toFun q = z := end_inverse_eq D i G hs hqT
      have ht : q.2 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨hqS.1.lt_of_ne ?_,hqS.2.lt_of_ne ?_⟩
        · intro hh
          have hb := (a).boundary q hqT (Or.inl hh.symm)
          rw [he] at hb
          exact (ne_of_lt (mem_ball_zero_iff.mp hz)) (mem_sphere_zero_iff_norm.mp hb)
        · intro hh
          have hb := (a).boundary q hqT (Or.inr hh)
          rw [he] at hb
          exact (ne_of_lt (mem_ball_zero_iff.mp hz)) (mem_sphere_zero_iff_norm.mp hb)
      exact hEnv (by rw [endImage_eq_image]; exact ⟨q,(mem_endInterior_iff_signedEndLength i).2 ⟨hpos,ht⟩,he⟩)
    have hNear := ((continuous_signedEndLength i).continuousAt.comp hΓ.continuousAt).eventually
      (gt_mem_nhds (hsign.trans_lt hr))
    have hEq : d.surface.indicator (fun w ↦ B ((Γ) w) (ξ ((Γ) w))) =ᶠ[𝓝 z] fun _ ↦ (0 : V) := by
      filter_upwards [hNear] with w hw
      exact insertedSection_zero D i G B ξ hZero hw.le
    rw [indicator_of_notMem hEnv,weightedJet,fderivWithin_of_mem_nhds hSurf]
    simp [hEq.eq_of_nhds,hEq.fderiv_eq]

variable (hS : S.Valid d) (hC : CylindricalOnEnds D S δ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

private def writeEndJetAmbient (B : Point → W →L[ℝ] V)
    (hBound : MemLp (stripFibreJetField B) ∞ μ) :
    Lp (Jet W) p μ →L[ℝ] Lp (Jet V) p S.measure :=
  (writeEndLp D hS hC i p (Γ) (inverseEnd_continuousOn D i G)
      (fun _ hq ↦ inverseEnd_eq D i G hq)).comp
    (Lp.operatorMultiplication p (hBound.toLp (stripFibreJetField B)))

private theorem writeEndJetAmbient_ae (B : Point → W →L[ℝ] V)
    (hBound : MemLp (stripFibreJetField B) ∞ μ) (v : Lp (Jet W) p μ) :
    (writeEndJetAmbient D i G hS hC p B hBound v : ℂ → Jet V) =ᵐ[S.measure]
      (Env).indicator (fun z ↦ stripFibreJetField B ((Γ) z) (v ((Γ) z))) := by
  let b := hBound.toLp (stripFibreJetField B)
  let P := Lp.operatorMultiplication p b v
  have hRaw : (P : Point → Jet V) =ᵐ[μ] fun q ↦ stripFibreJetField B q (v q) := by
    filter_upwards [Lp.operatorMultiplication_ae b v,hBound.coeFn_toLp] with q hq hb
    exact hq.trans (by rw [hb])
  have hMeasures : (volume : Measure Point).restrict (U) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hInv := measurePreserving_endInverse D hS hC i (Γ) (inverseEnd_continuousOn D i G)
    (fun _ hq ↦ inverseEnd_eq D i G hq)
  have hMeas := (isOpen_endImage (a)).measurableSet
  have hOn : (fun z ↦ P ((Γ) z)) =ᵐ[S.measure.restrict (Env)]
      fun z ↦ stripFibreJetField B ((Γ) z) (v ((Γ) z)) := by
    filter_upwards [hInv.quasiMeasurePreserving.tendsto_ae.eventually (hRaw.filter_mono (ae_mono hMeasures)),
      ae_restrict_mem hMeas] with z hz hW
    rwa [indicator_of_mem hW] at hz
  exact (writeEndLp_ae D hS hC i p (Γ) (inverseEnd_continuousOn D i G)
      (fun _ hq ↦ inverseEnd_eq D i G hq) P).trans
    ((ae_eq_restrict_iff_indicator_ae_eq₀ hMeas.nullMeasurableSet).mp hOn)

variable (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)

private theorem writeEndJetAmbient_mapsTo (B : Point → W →L[ℝ] V)
    (hB : ContDiffOn ℝ ∞ B closedStrip) (hBound : MemLp (stripFibreJetField B) ∞ μ)
    {r : ℝ} (hr : 0 < r) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (B (s,if b then 1 else 0)) (Q b s) (F (side b) ((a).toFun (s,if b then 1 else 0)))) :
    MapsTo (writeEndJetAmbient D i G hS hC p B hBound) (StripW1p δ Q p) (PolygonW1p S d F p) := by
  let L := writeEndJetAmbient D i G hS hC p B hBound
  let P := (PolygonW1p S d F p).comap L.toLinearMap
  have hP : IsClosed (P : Set (Lp (Jet W) p μ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ (stripCore δ Q p) ≤ P := by
    apply Submodule.span_le.2
    rintro v ⟨ξ,hξ,hK,hξQ,hξv⟩
    let η := d.surface.indicator (fun z ↦ B ((Γ) z) (ξ ((Γ) z)))
    have hSmooth : ContDiffOn ℝ ∞ η d.surface := by
      apply ((hB.clm_apply hξ).comp (fun _ hz ↦
        (G.smooth _ hz).contDiffWithinAt)
        (fun _ hz ↦ G.strip _ hz)).congr
      intro z hz
      exact indicator_of_mem hz _
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨η,hSmooth,insertedSection_support D i G B ξ hK hr hZero,?_,?_⟩
    · intro j z hz
      by_cases hη : η z = 0
      · rw [hη]
        exact (F j z).zero_mem
      have hSupp : z ∈ support η := hη
      obtain ⟨hs,hT,hd⟩ := surface_inv_signed D i G B ξ hr hZero hSupp
      let q := (Γ) z
      have he : (a).toFun q = z := end_inverse_eq D i G hs hT
      have hzB : z ∈ discBoundary := by
        have hh : z ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨j,hz⟩
        rw [DiscBoundaryExpansion.originalSides_partition d] at hh
        exact hh.2
      have ht : q.2 = 0 ∨ q.2 = 1 := by
        by_contra! hh
        have hInt := (mem_endInterior_iff_signedEndLength i).2
          ⟨hr.trans hd,⟨hT.2.1.lt_of_ne hh.1.symm,hT.2.2.lt_of_ne hh.2⟩⟩
        have hzO := (a).mapsTo_interior q (show q ∈ interior (T) from hInt)
        rw [he] at hzO
        exact (ne_of_lt (mem_ball_zero_iff.mp hzO)) (mem_sphere_zero_iff_norm.mp hzB)
      have hEdge (b : Bool) (hb : q.2 = if b then 1 else 0) : η z ∈ F j z := by
        have hq' : q = (q.1,if b then 1 else 0) := Prod.ext rfl hb
        have hT' : (q.1,if b then 1 else 0) ∈ (T) := hq' ▸ hT
        have hz' : z ∈ d.side (side b) := by
          have hh := hSide b q.1 hT'
          rwa [← hq',he] at hh
        have hj : j = side b := by
          by_contra h
          exact (Set.disjoint_left.mp (DiscBoundaryExpansion.originalSides_separated d h)) hz hz'
        have hξ' : ξ (q.1,if b then 1 else 0) ∈ Q b q.1 := by
          cases b
          · exact (hξQ q.1).1
          · exact (hξQ q.1).2
        have hMem := hPlane b q.1 hT' hξ'
        rw [← hq',he,← hj] at hMem
        rw [show η z = _ from indicator_of_mem hs _]
        exact hMem
      exact ht.elim (hEdge false) (hEdge true)
    · have hMeasures : (volume : Measure Point).restrict (U) ≤ μ :=
        Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
      have hInv := measurePreserving_endInverse D hS hC i (Γ) (inverseEnd_continuousOn D i G)
        (fun _ hq ↦ inverseEnd_eq D i G hq)
      have hMeas := (isOpen_endImage (a)).measurableSet
      have hOn : (fun z ↦ stripFibreJetField B ((Γ) z) (v ((Γ) z))) =ᵐ[S.measure.restrict (Env)]
          fun z ↦ stripFibreJetField B ((Γ) z) (stripJet δ ξ ((Γ) z)) := by
        filter_upwards [hInv.quasiMeasurePreserving.tendsto_ae.eventually (hξv.filter_mono (ae_mono hMeasures)),
          ae_restrict_mem hMeas] with z hz hW
        rw [indicator_of_mem hW] at hz
        rw [hz]
      have hInd := (ae_eq_restrict_iff_indicator_ae_eq₀ hMeas.nullMeasurableSet).mp hOn
      change (L v : ℂ → Jet V) =ᵐ[S.measure] weightedJet S d η
      filter_upwards [writeEndJetAmbient_ae D i G hS hC p B hBound v,hInd,
        ae_restrict_mem isOpen_ball.measurableSet] with z hz hI hO
      rw [hz,hI,insertedSection_weightedJet D i G hC B hB hr hZero ξ hξ hO]
  exact fun _ hv ↦ (Submodule.topologicalClosure_minimal _ hspan hP) hv

/-- Insertion by the actual selected affine end inverse and a smooth seam cutoff,
with the model strip planes mapping to the original moving polygon traces. -/
def writeEndW1pInv (B : Point → W →L[ℝ] V)
    (hB : ContDiffOn ℝ ∞ B closedStrip)
    (bound : ℝ) (hBound : ∀ q ∈ openStrip, ‖B q‖ + ‖fderiv ℝ B q‖ ≤ bound)
    {r : ℝ} (hr : 0 < r) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (B (s,if b then 1 else 0)) (Q b s) (F (side b) ((a).toFun (s,if b then 1 else 0)))) :
    StripW1p δ Q p →L[ℝ] PolygonW1p S d F p :=
  let hLp := memLp_top_stripFibreJetField_of_bound B
    ((hB.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)) bound hBound
  let L := writeEndJetAmbient D i G hS hC p B hLp
  (L.comp (StripW1p δ Q p).subtypeL).codRestrict _
    (fun v ↦ writeEndJetAmbient_mapsTo D i G hS hC p F Q B hB hLp hr hZero side hSide hPlane v.property)

/-- The exact value and both derivative slots after insertion use the actual
inverse coordinates and shrink to zero off the selected end. -/
theorem writeEndW1pInv_ae (B : Point → W →L[ℝ] V)
    (hB : ContDiffOn ℝ ∞ B closedStrip)
    (bound : ℝ) (hBound : ∀ q ∈ openStrip, ‖B q‖ + ‖fderiv ℝ B q‖ ≤ bound)
    {r : ℝ} (hr : 0 < r) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → B q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (B (s,if b then 1 else 0)) (Q b s) (F (side b) ((a).toFun (s,if b then 1 else 0))))
    (v : StripW1p δ Q p) :
    ((writeEndW1pInv D i G hS hC p F Q B hB bound hBound hr hZero side hSide hPlane v).val : ℂ → Jet V)
      =ᵐ[S.measure] (Env).indicator (fun z ↦
        let q := (Γ) z
        let j := v.val q
        (B q j.1,B q j.2.1 + fderiv ℝ B q (1,0) j.1,B q j.2.2 + fderiv ℝ B q (0,1) j.1)) := by
  let hLp := memLp_top_stripFibreJetField_of_bound B
    ((hB.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)) bound hBound
  exact (writeEndJetAmbient_ae D i G hS hC p B hLp v.val).trans
    (Filter.EventuallyEq.of_eq (by simp only [stripFibreJetField_apply]))

end JainFirst.Unconditional.Polygon.Caps
