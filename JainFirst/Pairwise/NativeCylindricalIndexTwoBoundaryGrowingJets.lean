module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTimedCoefficients
public import JainFirst.StripGluingSplice
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceGrowingFeatureJets
import all JainFirst.StripGluingSplice

/-!
# Uniform compact capture of the actual growing cylindrical neck jets

The true first jets keep transverse time, cutoff and cutoff derivative.
The whole physical band after one fixed trim, not only a fixed-size
window, stays in one compact subset of the original displaced ball's
open feature region. No compact target assumption is used.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.GrowingJets

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.StripGluing
open TauCeti.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Feature" => (X × Y × ℝ)
local notation "FeatureJet" => (Feature × (Point →L[ℝ] Feature))
local notation "TimedJet" => (ℝ × FeatureJet)

/-- The actual closed-width shifted jets are close to their stationary
comparison after one fixed trim from each of the original core locations. -/
theorem spatialSpliceMiddleFeatureJet_close_after_fixedTrim
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (Dl : ℝ → Point →L[ℝ] X) (Dr : ℝ → Point →L[ℝ] Y)
    (h₀ : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-Dl t‖ < ε)
    (h₁ : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-Dr t‖ < ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ T ≥ (0 : ℝ), ∀ ℓ : ℝ, ∀ z ∈ S, |z.1| ≤ ℓ-T →
      dist (spatialSpliceMiddleFeature L R ℓ z,
        fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z)
        (spatialSpliceStationaryFeatureJet l r Dl Dr z) < ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h₀ ε hε)
  obtain ⟨b,hb⟩ := eventually_atBot.1 (h₁ ε hε)
  let T := max (max a (-b)) 0
  have haT : a ≤ T := (le_max_left a (-b)).trans (le_max_left _ _)
  have hbT : -b ≤ T := (le_max_right a (-b)).trans (le_max_left _ _)
  refine ⟨T,le_max_right _ _,fun ℓ z hz hs ↦ ?_⟩
  have hRange := abs_le.mp hs
  change z.2 ∈ Icc (0 : ℝ) 1 at hz
  have hLeft := ha (z.1+ℓ) (by linarith only [haT,hRange.1]) z.2 hz
  have hRight := hb (z.1-ℓ) (by linarith only [hbT,hRange.2]) z.2 hz
  rw [dist_eq_norm,spatialSpliceStationaryFeatureJet,fderivWithin_spatialSpliceMiddleFeature L R ℓ hL hR hz]
  have hValue : ‖spatialSpliceMiddleFeature L R ℓ z-(l z.2,r z.2,pregluingCutoff z.1)‖ < ε := by
    change ‖(L (z.1+ℓ,z.2+0),R (z.1-ℓ,z.2-0),pregluingCutoff z.1)-
        (l z.2,r z.2,pregluingCutoff z.1)‖ < ε
    simp only [add_zero,sub_zero,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_lt_iff]
    exact ⟨hLeft.1,hRight.1,hε⟩
  let A := fderivWithin ℝ L S (z+(ℓ,0))
  let B := fderivWithin ℝ R S (z-(ℓ,0))
  let C := deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hJet : A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C) =
      (A-Dl z.2).prod ((B-Dr z.2).prod 0) := by
    ext <;> simp
  have hA : ‖A-Dl z.2‖ < ε := by
    have e : z+(ℓ,0) = (z.1+ℓ,z.2) := by ext <;> simp
    simpa only [A,e] using hLeft.2
  have hB : ‖B-Dr z.2‖ < ε := by
    have e : z-(ℓ,0) = (z.1-ℓ,z.2) := by ext <;> simp
    simpa only [B,e] using hRight.2
  have hRest : ‖(B-Dr z.2).prod (0 : Point →L[ℝ] ℝ)‖ < ε := by
    rw [ContinuousLinearMap.opNorm_prod]
    exact max_lt hB (by simpa only [norm_zero] using hε)
  have hD : ‖A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C)‖ < ε := by
    rw [hJet,ContinuousLinearMap.opNorm_prod]
    exact max_lt hA hRest
  change max ‖spatialSpliceMiddleFeature L R ℓ z-(l z.2,r z.2,pregluingCutoff z.1)‖
      ‖A.prod (B.prod C)-(Dl z.2).prod ((Dr z.2).prod C)‖ < ε
  exact max_lt hValue hD

/-- The actual translated first jet, including the original transverse
time at which the compatible structure is read. -/
def actualTimedJet (L : Point → X) (R : Point → Y) (ℓ : ℝ) (z : Point) : TimedJet :=
  (z.2,spatialSpliceMiddleFeature L R ℓ z,
    fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z)

omit [FiniteDimensional ℝ E] in
/-- One compact set captures the actual growing-neck jets inside the
SAME open feature ball. It keeps both the actual cutoff and derivative;
there is no replacement of this spatial jet by the stationary one. -/
theorem exists_compact_actualTimedJets_after_fixedTrim
    [ProperSpace TimedJet]
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L S) (hR : ContDiffOn ℝ ∞ R S)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hFaceL : ∀ t ∈ Width, l t = a (chordFinish,chordParameter t))
    (hFaceR : ∀ t ∈ Width, r t = b (chordStart,chordParameter t))
    (hTailL : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ Width,
      ‖L (s,t)-l t‖ < ε ∧ ‖fderivWithin ℝ L S (s,t)-(fderiv ℝ l t).comp dt‖ < ε)
    (hTailR : ∀ ε > (0 : ℝ), ∀ᶠ s in atBot, ∀ t ∈ Width,
      ‖R (s,t)-r t‖ < ε ∧ ‖fderivWithin ℝ R S (s,t)-(fderiv ℝ r t).comp dt‖ < ε) :
    ∃ (K : Set TimedJet) (T : ℝ), IsCompact K ∧ 0 ≤ T ∧
      (∀ q ∈ K, q.2.1 ∈ N.features) ∧
      ∀ ℓ : ℝ, ∀ z ∈ S, |z.1| ≤ ℓ-T → actualTimedJet L R ℓ z ∈ K := by
  let d (t : ℝ) := (fderiv ℝ l t).comp dt
  let e (t : ℝ) := (fderiv ℝ r t).comp dt
  let D := cutoffDerivativeBound
  let f (p : ℝ × ℝ × ℝ) : TimedJet :=
    (p.1,(l p.1,r p.1,p.2.1),
      (d p.1).prod ((e p.1).prod (p.2.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
  let W := Width ×ˢ Width ×ˢ Icc (-D) D
  let K₀ := f '' W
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
  have hf : Continuous f := continuous_fst.prodMk (hValue.prodMk hDerivative)
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hf
  have hU : IsOpen U := N.features_isOpen.preimage (continuous_fst.comp continuous_snd)
  have hK₀U : K₀ ⊆ U := by
    rintro _ ⟨⟨t,β,γ⟩,hp,rfl⟩
    change (l t,r t,β) ∈ N.features
    rw [hFaceL t hp.1,hFaceR t hp.1]
    exact N.endpoint_features (chordParameter t) β hp.2.1
  obtain ⟨ε,hε,hεU⟩ := hK₀.exists_cthickening_subset_open hU hK₀U
  obtain ⟨T,hT,hTrim⟩ := spatialSpliceMiddleFeatureJet_close_after_fixedTrim
    L R hL hR l r d e hTailL hTailR hε
  refine ⟨cthickening ε K₀,T,hK₀.cthickening,hT,fun _ hp ↦ hεU hp,?_⟩
  intro ℓ z hz hs
  have hDeriv : |deriv pregluingCutoff z.1| ≤ D := abs_deriv_cutoff_le z.1
  have hStationary : (z.2,spatialSpliceStationaryFeatureJet l r d e z) ∈ K₀ := by
    refine ⟨(z.2,pregluingCutoff z.1,deriv pregluingCutoff z.1),?_,rfl⟩
    exact ⟨hz,⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩,abs_le.mp hDeriv⟩
  have hNear := hTrim ℓ z hz hs
  apply mem_cthickening_of_dist_le _ _ ε K₀ hStationary
  change dist (z.2,(spatialSpliceMiddleFeature L R ℓ z,
    fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) S z))
      (z.2,spatialSpliceStationaryFeatureJet l r d e z) ≤ ε
  rw [Prod.dist_eq, dist_self]
  exact max_le_iff.mpr ⟨le_of_lt hε, hNear.le⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.GrowingJets
