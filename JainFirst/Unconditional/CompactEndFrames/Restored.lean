module

public import JainFirst.Unconditional.CompactEndFrames.Joint
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored

/-! A restored physical map on one source times the real increment. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingFrames
open NativeSelectedContinuationSection NativeRelativeContinuation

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
local notation "Parameter" => ℝ × Λ

variable {Edge : Type} [Fintype Edge]
local notation "Fibre" => (Dart Edge → R²)
local notation "Target" => (Dart Edge → UnitSphere)
local notation "Ambient" => (Dart Edge → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Dminus Dmiddle : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) Dminus Dmiddle)
  (Qr : CompactContinuationFamily (E := Edge) Dmiddle Dminus) (bf br : HilbertParameters)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart Edge → EuclideanSpace ℝ (Fin 2))}
  (S : SpatialStripTube (sphereProductModel (Dart Edge)) (M := Dart Edge → UnitSphere) δ planes)
  (T₀ : ℝ)

local instance compactEndRestoredLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "State" => StripW1p δ planes 4
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

theorem compact_restored_at_interior_neck [ProperSpace (X × ((ℝ × ℝ) →L[ℝ] X))]
    (normalize : Ambient → Target) {O : Set Ambient} (hO : IsOpen O)
    (hN : ContMDiffOn 𝓘(ℝ,Ambient) (sphereProductModel (Dart Edge)) ∞ normalize O)
    (hiO : MapsTo incl univ O) (hleft : LeftInverse normalize incl)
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
      domain readout O)
    (hU : IsOpen U) {B : Set Jet(X)} (hB : IsCompact B) (hBU : B ⊆ U)
    (hVal : ∀ z, background z ∈ B) (c : Λ)
    (l r : ℝ) (hDefect : ∀ z ∈ openStrip, z.1 ∉ Icc l r →
      continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br T₀ c) (S.map 0) z = 0) :
    ∃ Ψ : State × ℝ → Y, ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set ℝ)) ∧
      ∀ b ∈ S.core, ∀ σ ∈ Ioo (-1 : ℝ) 1,
        (Ψ (b,σ) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • S.frame b z
          (continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br (T₀+σ) c)
            (S.map b) z) := by
  obtain ⟨G,F,hG,hF,hGN,hFN⟩ :=
    compact_coefficients_of_retained_readout Qf Qr bf br S T₀ incl normalize hO
      (incl).contMDiff hN hiO hleft readout hr clock hc χ hχ hClock hRead
      background U hBg hJet hDomain
  let p : Parameter := (T₀,c)
  have hp : p ∈ compactNeckNeighborhood T₀ := mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p)
  let D := fun q : Parameter ↦ selectedCompactRelativeData Qf Qr bf br q.1 q.2
  have hv := offset_vanish_of_window S (D p) background (fun x ↦ F (p,x)) (hFN p hp) l r hDefect
  have hF0 : ContinuousOn (fun y ↦ F (p,y,0)) B :=
    hF.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hy ↦ ⟨mem_univ _,hBU hy,mem_ball_self S.radius_pos⟩)
  obtain ⟨offset,hOff⟩ := exists_offset_of_window δ background hB hVal (fun x ↦ F (p,x)) hF0 l r hv
  have hfreeze := compact_coefficient_freeze Qf Qr bf br S p background F hFN
  obtain ⟨Φ,hs,hphys⟩ := S.exists_restored_compact_family D p background U hU G F hG hF hBg
    (compactNeckNeighborhood T₀) hGN hFN (|T₀|+2) hfreeze offset hOff
  refine ⟨fun y ↦ Φ (y.1,T₀+y.2,c),hs.comp
    (contDiff_fst.prodMk ((contDiff_const.add contDiff_snd).prodMk contDiff_const)).contDiffOn
    (fun y hy ↦ ⟨hy.1,mem_univ _⟩),?_⟩
  intro b hb σ hσ
  exact hphys b hb (T₀+σ,c) (show T₀+σ ∈ Ioo (T₀-1) (T₀+1) from
    ⟨by linarith [hσ.1],by linarith [hσ.2]⟩)

end JainFirst.Pairwise.NativeRelativeContinuationSection
