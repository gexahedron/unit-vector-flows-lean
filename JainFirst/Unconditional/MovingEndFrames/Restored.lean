module

public import JainFirst.Unconditional.MovingEndFrames.Joint
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored

/-! A restored physical map on one source times the real increment. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingFrames
open NativeSelectedContinuationSection NativeRelativeContinuationMoving
  NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel Index))
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (hform : form.IsNondegenerate)
  {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)
  {δ : ℝ} {planes : Bool → ℝ →
    Submodule ℝ ((ℂ × (R² × R²)) × (Index → R²))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel Index))
    (M := CobordismFixedBoundaryAmbient (Index → UnitSphere)) δ planes) (T₀ : ℝ)

local instance movingEndRestoredLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "State" => StripW1p δ planes 4
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

include hform in
theorem moving_restored_at_positive_neck [ProperSpace (X × ((ℝ × ℝ) →L[ℝ] X))]
    (readout : X × Fibre → Ambient) (hr : ContDiff ℝ ∞ readout)
    (clock : X → Point) (hc : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (hClock : ∀ z ∈ Floer.closedStrip,
      clock (χ z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      readout (χ z, x) = incl (S.tube (z, x)))
    (background : Point →ᵇ Jet(X)) (U : Set Jet(X))
    (hBg : background ∈ boundedCompositionDomain U)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      domain readout (ambientSphereOpen (D := Index)))
    (hU : IsOpen U) {B : Set Jet(X)} (hB : IsCompact B) (hBU : B ⊆ U)
    (hVal : ∀ z, background z ∈ B) (c : Λ × Λ)
    (l r : ℝ) (hDefect : ∀ z ∈ openStrip, z.1 ∉ Icc l r →
      continuationNativeResidual (translatedData Kplus Kminus bplus bminus T₀ c) (S.map 0) z = 0) :
    ∃ Ψ : State × ℝ → Y, ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set ℝ)) ∧
      ∀ b ∈ S.core, ∀ σ ∈ Ioo (-1 : ℝ) 1,
        (Ψ (b,σ) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (relativeMovingTube W forward S T₀ (T₀+σ)).frame b z
            (continuationNativeResidual (translatedData Kplus Kminus bplus bminus (T₀+σ) c)
              ((relativeMovingTube W forward S T₀ (T₀+σ)).map b) z) := by
  obtain ⟨G,F,hG,hF,hGN,hFN⟩ :=
    moving_coefficients_of_retained_readout W forward hform Kplus Kminus bplus bminus S T₀
      readout hr clock hc χ hχ hClock hRead background U hBg hJet hDomain
  let p : Parameter := (T₀,c)
  have hp : p ∈ movingNeckNeighborhood T₀ := mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p)
  let D := fun q : Parameter ↦ translatedData Kplus Kminus bplus bminus q.1 q.2
  let g := fun q : Parameter ↦ relativeContinuationTubeGauge (D := Index) W forward T₀ q.1
  have hv := offset_vanish_of_window (relativeMovingTube W forward S T₀ T₀) (D p) background
    (fun x ↦ F (p,x)) (hFN p hp) l r (by rw [relativeMovingTube_map_reference]; exact hDefect)
  have hF0 : ContinuousOn (fun y ↦ F (p,y,0)) B :=
    hF.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hy ↦ ⟨mem_univ _,hBU hy,mem_ball_self S.radius_pos⟩)
  obtain ⟨offset,hOff⟩ := exists_offset_of_window δ background hB hVal (fun x ↦ F (p,x)) hF0 l r hv
  have hfreeze := moving_coefficient_freeze W forward Kplus Kminus bplus bminus S p background F hFN
  obtain ⟨Φ,hs,hphys⟩ := S.exists_restored_gauge_family D p g background U hU G F hG hF hBg
    (movingNeckNeighborhood T₀) hGN hFN (|T₀|+3) hfreeze offset hOff
  refine ⟨fun y ↦ Φ (y.1,T₀+y.2,c),hs.comp
    (contDiff_fst.prodMk ((contDiff_const.add contDiff_snd).prodMk contDiff_const)).contDiffOn
    (fun y hy ↦ ⟨hy.1,mem_univ _⟩),?_⟩
  intro b hb σ hσ
  exact hphys b hb (T₀+σ,c) (show T₀+σ ∈ Ioo (T₀-1) (T₀+1) from
    ⟨by linarith [hσ.1],by linarith [hσ.2]⟩)

end JainFirst.Pairwise.NativeRelativeContinuationSection
