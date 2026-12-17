module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryExteriorSymbol
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
public import JainFirst.Floer.V4.PairExistence.CompactSpliceUniformModel
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTimedCoefficients
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.StripGluingSplice
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact time-dependent middle comparison. The stationary limiting
feature jet is not the zero feature jet: it retains derivatives of the
actual time-dependent compact frame and of the real cutoff. Using the
germ of the constant physical chord and constant fibre identification
makes the two mixed contributions vanish without freezing the physical
structure at a transverse time. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients

open JainFirst.Analysis Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => (Icc (0 : ℝ) 1)
local notation "S" => (closedStrip)

section TimedModel
variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

local notation "Jet" => (Z × (Point →L[ℝ] Z))
local notation "TimedJet" => (ℝ × Jet)
local notation "Centre" => ((E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) × (Point →L[ℝ] (E →L[ℝ] E)))

variable (Φ : Z × E → E) (J : ℝ × E → (E →L[ℝ] E))

/-- Actual transverse-time J coefficient, geometric zeroth derivative,
inverse moving frame and its actual first spatial jet. -/
@[expose] def timedCentreModel (q : TimedJet) : Centre :=
  (principal Φ J (q,0), fiberDerivative (zeroth Φ J) (q,0),
    compactSpliceCentreFrame Φ q.2.1,
    (fderiv ℝ (compactSpliceCentreFrame Φ) q.2.1).comp q.2.2)

theorem contDiffAt_timedCentreModel {p : TimedJet}
    (hΦ : ContDiffAt ℝ ∞ Φ (p.2.1,0))
    (hJ : ContDiffAt ℝ ∞ J (p.1,Φ (p.2.1,0)))
    (hInv : (fiberDerivative Φ (p.2.1,0)).IsInvertible) :
    ContDiffAt ℝ ∞ (timedCentreModel Φ J) p := by
  obtain ⟨hP,hZ⟩ := contDiffAt_timedCoefficients Φ J (p := (p,(0 : E))) hΦ hJ hInv
  have h0 : ContDiffAt ℝ ∞ (fun y : TimedJet ↦ (y,(0 : E))) p :=
    contDiffAt_id.prodMk contDiffAt_const
  have hZ' := (((hZ.fderiv_right (m := ∞) (by simp)).comp p h0).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ TimedJet E)))
  have hF : ContDiffAt ℝ ∞ (compactSpliceCentreFrame Φ) p.2.1 :=
    ((((hΦ.fderiv_right (m := ∞) (by simp)).comp p.2.1
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z E)))).clm_inverse hInv
  have hF₀ : ContDiffAt ℝ ∞ (fun y : TimedJet ↦ y.2.1) p := contDiff_fst.contDiffAt.comp p contDiff_snd.contDiffAt
  have hF₁ : ContDiffAt ℝ ∞ (fun y : TimedJet ↦ y.2.2) p := contDiff_snd.contDiffAt.comp p contDiff_snd.contDiffAt
  have hF' := ((hF.fderiv_right (m := ∞) (by simp)).comp p hF₀).clm_comp hF₁
  exact (hP.comp p h0).prodMk (hZ'.prodMk ((hF.comp p hF₀).prodMk hF'))

theorem timedCentreModel_eq_compactSpliceCentreModel {p : TimedJet}
    (hΦ : ContDiffAt ℝ ∞ Φ (p.2.1,0))
    (hJ : ContDiffAt ℝ ∞ J (p.1,Φ (p.2.1,0)))
    (hInv : (fiberDerivative Φ (p.2.1,0)).IsInvertible) :
    timedCentreModel Φ J p = compactSpliceCentreModel Φ (fun x ↦ J (p.1,x)) p.2 := by
  have hJ' : ContDiffAt ℝ ∞ (fun x ↦ J (p.1,x)) (Φ (p.2.1,0)) :=
    hJ.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hD₁ := (contDiffAt_timedCoefficients Φ J (p := (p,(0 : E))) hΦ hJ hInv).2
  have hD₂ := (contDiffAt_compactSpliceCoefficients Φ (fun x ↦ J (p.1,x))
    (b := (p.2,(0 : E))) hΦ hJ' hInv).2
  have hZ : fiberDerivative (zeroth Φ J) (p,0) =
      fiberDerivative (compactSpliceLowerOrder Φ (fun x ↦ J (p.1,x))) (p.2,0) :=
    (hasFDerivAt_fiberDerivative _ (hD₁.differentiableAt (by simp))).fderiv.symm.trans
      (hasFDerivAt_fiberDerivative _ (hD₂.differentiableAt (by simp))).fderiv
  unfold timedCentreModel compactSpliceCentreModel
  rw [hZ]
  rfl

/-- At the actual limiting spatial feature germ both derivative terms of
the original inverse frame vanish. J remains its actual J(w.2,0). -/
theorem timedCentreModel_eq_stationaryGerm
    (q : Point → Z) (w : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q w,0)) (hJ : ContDiffAt ℝ ∞ J (w.2,0))
    (hq : ContDiffAt ℝ ∞ q w)
    (hZero : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hFrame : (fun z : Point ↦ fiberDerivative Φ (q z,0)) =ᶠ[𝓝 w] fun _ ↦ 1) :
    timedCentreModel Φ J (w.2,q w,fderiv ℝ q w) = (J (w.2,0),0,1,0) := by
  have hv : Φ (q w,0) = 0 := hZero.self_of_nhds
  have hInv : (fiberDerivative Φ (q w,0)).IsInvertible := by
    rw [show fiberDerivative Φ (q w,0) = 1 from hFrame.self_of_nhds]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hJT : ContDiffAt ℝ ∞ (fun x ↦ J (w.2,x)) 0 :=
    hJ.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  rw [timedCentreModel_eq_compactSpliceCentreModel Φ J hΦ
    (by simpa only [hv] using hJ) hInv]
  exact compactSpliceCentreModel_eq_stationary Φ (fun x ↦ J (w.2,x)) q w hΦ hJT hq hZero hFrame

end TimedModel


section Uniform
open TauCeti.Floer
open JainFirst.StripGluing (cutoffDerivativeBound abs_deriv_cutoff_le)

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Feat" => (X × Y × ℝ)
local notation "TimedJet" => (ℝ × (Feat × (Point →L[ℝ] Feat)))
local notation "dt" => (ContinuousLinearMap.snd ℝ ℝ ℝ)

variable (a : C(Square,X)) (b : C(Square,Y))
  {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
  {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
  (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
  (J : ℝ × E → (E →L[ℝ] E))

local notation "Λ" => (compactChordSplice F₀ F₁ eL eR)

/-- Uniform closeness of both real centre symbol slots and the real
inverse-frame jet throughout the growing trimmed neck. The limiting
feature jet retains the actual cutoff derivative and t-dependent
stationary features. Only the exact physical stationary germ removes
their contributions from the limiting operator. -/
theorem timedCentreModel_close_after_fixedTrim
    {V : Set E} (hV : IsOpen V) (hV₀ : (0 : E) ∈ V) (hVball : ball 0 rChart ⊆ V)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ V))
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hFaceL : ∀ t ∈ Width, l t = a (chordFinish,chordParameter t))
    (hFaceR : ∀ t ∈ Width, r t = b (chordStart,chordParameter t))
    (hTailL : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ Width,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-(fderiv ℝ l t).comp dt‖ < ε)
    (hTailR : ∀ ε > (0 : ℝ), ∀ᶠ s in atBot, ∀ t ∈ Width,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-(fderiv ℝ r t).comp dt‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ ℓ z, z ∈ openStrip → |z.1| ≤ ℓ-T →
      (GrowingJets.actualTimedJet L R ℓ z).2.1 ∈ N.features ∧
      dist (timedCentreModel Λ J (GrowingJets.actualTimedJet L R ℓ z)) (J (z.2,0),0,1,0) < ε := by
  let d (t : ℝ) := (fderiv ℝ l t).comp dt
  let e (t : ℝ) := (fderiv ℝ r t).comp dt
  let w (p : ℝ × ℝ × ℝ) : TimedJet :=
    (p.1,(l p.1,r p.1,p.2.1),
      (d p.1).prod ((e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
  let K := w '' (Width ×ˢ Width ×ˢ Icc (-cutoffDerivativeBound) cutoffDerivativeBound)
  let U := (fun q : TimedJet ↦ q.2.1) ⁻¹' N.features
  have hd : Continuous d := (hl.continuous_fderiv (by simp)).clm_comp continuous_const
  have he : Continuous e := (hr.continuous_fderiv (by simp)).clm_comp continuous_const
  have hValue : Continuous (fun p : ℝ × ℝ × ℝ ↦ (l p.1,r p.1,p.2.1)) :=
    (hl.continuous.comp continuous_fst).prodMk
      ((hr.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hInner : Continuous (fun p : ℝ × ℝ × ℝ ↦
      (e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((he.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).smul continuous_const))
  have hDerivative : Continuous (fun p : ℝ × ℝ × ℝ ↦
      (d p.1).prod ((e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hd.comp continuous_fst).prodMk hInner)
  have hw : Continuous w := continuous_fst.prodMk (hValue.prodMk hDerivative)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hw
  have hU : IsOpen U := N.features_isOpen.preimage (continuous_fst.comp continuous_snd)
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨t,β,γ⟩,hp,rfl⟩
    change (l t,r t,β) ∈ N.features
    rw [hFaceL t hp.1,hFaceR t hp.1]
    exact N.endpoint_features (chordParameter t) β hp.2.1
  have hC : ContinuousOn (timedCentreModel Λ J) U := by
    intro p hp
    have hf : p.2.1 ∈ N.features := hp
    have h0 := mem_ball_self (x := (0 : E)) N.radius_pos
    have hpN : (p.2.1,(0 : E)) ∈ N.features ×ˢ ball 0 N.radius := ⟨hf,h0⟩
    have hΦ := (N.smooth _ hpN).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hpN)
    have h := N.displaced _ hf 0 h0
    have hpJ : (p.1,Λ (p.2.1,0)) ∈ (univ : Set ℝ) ×ˢ V := ⟨mem_univ _,hVball h.2.2.2.2.1⟩
    have hJ' := (hJ _ hpJ).contDiffAt ((isOpen_univ.prod hV).mem_nhds hpJ)
    exact (contDiffAt_timedCentreModel Λ J hΦ hJ' h.2.2.2.2.2).continuousAt.continuousWithinAt
  obtain ⟨θ,hθ,hUniform⟩ := exists_uniform_near_compact_spliceModel (timedCentreModel Λ J)
    hK hU hKU hC hε
  obtain ⟨T,hT,hTrim⟩ := GrowingJets.spatialSpliceMiddleFeatureJet_close_after_fixedTrim
    L R hL hR l r d e hTailL hTailR hθ
  let f (z : Point) := (l z.2,r z.2,pregluingCutoff z.1)
  have hf : ContDiff ℝ ∞ f := (hl.comp contDiff_snd).prodMk
    ((hr.comp contDiff_snd).prodMk (contDiff_pregluingCutoff.comp contDiff_fst))
  have hjet (z : Point) : (f z,fderiv ℝ f z) = spatialSpliceStationaryFeatureJet l r d e z := by
    have hL' := (hl.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hR' := (hr.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hB : HasFDerivAt (fun w : Point ↦ pregluingCutoff w.1)
        (deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have h := (contDiff_pregluingCutoff (n := 1)).differentiable (by simp) z.1
      have hh := h.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_fst : HasFDerivAt _ _ z)
      have hScale : (ContinuousLinearMap.toSpanSingleton ℝ (deriv pregluingCutoff z.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) = deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro v
        change v.1 * deriv pregluingCutoff z.1 = deriv pregluingCutoff z.1 * v.1
        exact mul_comm _ _
      rw [hScale] at hh
      exact hh
    exact Prod.ext rfl (hL'.prodMk (hR'.prodMk hB)).fderiv
  have hStar (z : Point) (hz : z.2 ∈ Width) : (z.2,f z,fderiv ℝ f z) ∈ K := by
    rw [show (z.2,f z,fderiv ℝ f z) = (z.2,spatialSpliceStationaryFeatureJet l r d e z)
      from congrArg (fun x ↦ (z.2,x)) (hjet z)]
    exact ⟨(z.2,pregluingCutoff z.1,deriv pregluingCutoff z.1),
      ⟨hz,⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩,
        abs_le.mp (abs_deriv_cutoff_le z.1)⟩,rfl⟩
  have hExact (z : Point) (hz : z ∈ openStrip) :
      timedCentreModel Λ J (z.2,f z,fderiv ℝ f z) = (J (z.2,0),0,1,0) := by
    have hT : f z ∈ N.features := hKU (hStar z (Ioo_subset_Icc_self hz))
    have h0 := mem_ball_self (x := (0 : E)) N.radius_pos
    have hzN : (f z,(0 : E)) ∈ N.features ×ˢ ball 0 N.radius := ⟨hT,h0⟩
    have hΦ := (N.smooth _ hzN).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hzN)
    have hzJ : (z.2,(0 : E)) ∈ (univ : Set ℝ) ×ˢ V := ⟨mem_univ _,hV₀⟩
    have hJ' := (hJ _ hzJ).contDiffAt ((isOpen_univ.prod hV).mem_nhds hzJ)
    have hOpenNear : ∀ᶠ y : Point in 𝓝 z, y.2 ∈ Ioo (0 : ℝ) 1 :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
    have hNear : ∀ᶠ y : Point in 𝓝 z, y.2 ∈ Width :=
      hOpenNear.mono (fun _ hy ↦ Ioo_subset_Icc_self hy)
    refine timedCentreModel_eq_stationaryGerm Λ J f z hΦ hJ' hf.contDiffAt ?_ ?_
    · filter_upwards [hNear] with y hy
      change Λ ((l y.2,r y.2,pregluingCutoff y.1),0) = 0
      rw [hFaceL _ hy,hFaceR _ hy]
      exact N.endpoint_value _ _ ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩
    · filter_upwards [hNear] with y hy
      change fiberDerivative Λ ((l y.2,r y.2,pregluingCutoff y.1),0) = 1
      rw [hFaceL _ hy,hFaceR _ hy]
      exact N.endpoint_jacobian _ _ ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩
  refine ⟨T,hT,fun ℓ z hz hs ↦ ?_⟩
  have hDist := hTrim ℓ z (Ioo_subset_Icc_self hz) hs
  have hTimed : dist (GrowingJets.actualTimedJet L R ℓ z) (z.2,f z,fderiv ℝ f z) < θ := by
    change dist (z.2, (spatialSpliceMiddleFeature L R ℓ z,
      fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z)) (z.2, (f z,fderiv ℝ f z)) < θ
    rw [Prod.dist_eq, dist_self, hjet, max_lt_iff]
    exact ⟨hθ,hDist⟩
  have h := hUniform _ (hStar z (Ioo_subset_Icc_self hz)) _ hTimed
  rw [hExact z hz] at h
  exact h

end Uniform


section FrameBounds
variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "TimedJet" => (ℝ × (Z × (Point →L[ℝ] Z)))
local notation "FrameJet" => ((E →L[ℝ] E) × (Point →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) × (Point →L[ℝ] (E →L[ℝ] E)))

variable (Φ : Z × E → E)

local notation "V" => ((fun x : Z ↦ fiberDerivative Φ (x,(0 : E))))
set_option quotPrecheck false in
local notation "Vinv" => ((fun x : Z ↦ (V x).inverse))

/-- The physical direct frame and its inverse, including the complete
spatial first jets, expressed on the same captured finite features. -/
@[expose] def timedFrameJets (q : TimedJet) : FrameJet :=
  (V q.2.1,(fderiv ℝ V q.2.1).comp q.2.2,Vinv q.2.1,(fderiv ℝ Vinv q.2.1).comp q.2.2)

omit [CompleteSpace E] in
private theorem contDiffAt_timedFrameValue {q : Z}
    (hΦ : ContDiffAt ℝ ∞ Φ (q,0)) : ContDiffAt ℝ ∞ V q :=
  ((hΦ.fderiv_right (m := ∞) (by simp)).comp q (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z E))

/-- Uniform patch bounds from the compact capture of the exact selected
finite jet, in both directions. The original Γ and Γ inverse, not fitted
or independently regularized gauges, are the two frame fields. -/
theorem exists_timedFrameJets_normBound
    (K : Set TimedJet) (hK : IsCompact K)
    (hF : ∀ q ∈ K, ContDiffAt ℝ ∞ Φ (q.2.1,0) ∧ (V q.2.1).IsInvertible) :
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ‖timedFrameJets Φ q‖ ≤ C := by
  have hc : ContinuousOn (timedFrameJets Φ) K := by
    intro q hq
    have hV := contDiffAt_timedFrameValue Φ (hF q hq).1
    have hI := hV.clm_inverse (hF q hq).2
    have hL : ContDiffAt ℝ ∞ (fun z : TimedJet ↦ z.2.1) q :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    have hR : ContDiffAt ℝ ∞ (fun z : TimedJet ↦ z.2.2) q :=
      (contDiff_snd.comp contDiff_snd).contDiffAt
    have hV' := ((hV.fderiv_right (m := ∞) (by simp)).comp q hL).clm_comp hR
    have hI' := ((hI.fderiv_right (m := ∞) (by simp)).comp q hL).clm_comp hR
    exact (((hV.comp q hL).prodMk (hV'.prodMk ((hI.comp q hL).prodMk hI'))).continuousAt).continuousWithinAt
  have hnorm : ContinuousOn (fun q : TimedJet ↦ ‖timedFrameJets Φ q‖) K := by
    simp only [Prod.norm_def]
    have h₀ := (@continuous_norm (E →L[ℝ] E) _).comp_continuousOn hc.fst
    have h₁ := (@continuous_norm (Point →L[ℝ] (E →L[ℝ] E)) _).comp_continuousOn hc.snd.fst
    have h₂ := (@continuous_norm (E →L[ℝ] E) _).comp_continuousOn hc.snd.snd.fst
    have h₃ := (@continuous_norm (Point →L[ℝ] (E →L[ℝ] E)) _).comp_continuousOn hc.snd.snd.snd
    exact continuous_max.comp_continuousOn (h₀.prodMk
      (continuous_max.comp_continuousOn (h₁.prodMk
        (continuous_max.comp_continuousOn (h₂.prodMk h₃)))))
  obtain ⟨C,hC⟩ := hK.bddAbove_image hnorm
  exact ⟨max C 0,le_max_right _ _,fun q hq ↦ (hC (mem_image_of_mem _ hq)).trans (le_max_left _ _)⟩

/-- This finite bound really applies to the actual frame and inverse
first derivatives where the retained chart is valid, by differentiating
the physical moving-frame germ. -/
theorem timedFrameJets_eq_physicalGerm
    (Γ : Point → (E →L[ℝ] E)) (q : Point → Z) (z : Point)
    (hΓ : Γ =ᶠ[𝓝 z] V ∘ q) (hq : DifferentiableAt ℝ q z)
    (hΦ : ContDiffAt ℝ ∞ Φ (q z,0)) (hInv : (V (q z)).IsInvertible) :
    timedFrameJets Φ (z.2,q z,fderiv ℝ q z) =
      (Γ z,fderiv ℝ Γ z,(Γ z).inverse,fderiv ℝ (fun y : Point ↦ (Γ y).inverse) z) := by
  have hV := contDiffAt_timedFrameValue Φ hΦ
  have hI := hV.clm_inverse hInv
  have he : (fun y : Point ↦ (Γ y).inverse) =ᶠ[𝓝 z] Vinv ∘ q :=
    hΓ.mono (fun _ hw ↦ congrArg ContinuousLinearMap.inverse hw)
  exact Prod.ext hΓ.self_of_nhds.symm
    (Prod.ext (hΓ.fderiv_eq.trans (fderiv_comp z (hV.differentiableAt (by simp)) hq)).symm
      (Prod.ext he.self_of_nhds.symm
        (he.fderiv_eq.trans (fderiv_comp z (hI.differentiableAt (by simp)) hq)).symm))

end FrameBounds

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedCentreModel_eq_stationaryGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedCentreModel_eq_stationaryGerm

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedCentreModel_close_after_fixedTrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedCentreModel_close_after_fixedTrim

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.exists_timedFrameJets_normBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.exists_timedFrameJets_normBound

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedFrameJets_eq_physicalGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients.timedFrameJets_eq_physicalGerm
