module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactVerticalFrame
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-!
# The original completed state frame is the literal tapered physical frame

Read the very same actual weighted tube through its own finite background
readout. Equality near zero in the transverse fibre and the native
immersion force equality of the full tangent frame. In particular the
native completed section's raw symplectic form is the same constant form.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Recover the physical frame of the actual selected weighted section
through its literal original finite readout, including the two edge
traces. The completed state is not reselected. -/
theorem retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes) (z : Point) (hz : z ∈ closedStrip) :
    let v := planarGaugePullbackCenter W forward u
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix)
    let q := continuationPhysicalReadout W T.smoothReadout
    let a := (stripParameter z.1,chordParameter z.2)
    (∀ x ∈ ball (0 : Fibre) S.radius, q (χ a,x) = incl (S.tube (z,x))) →
    S.tube (z,0) = u a ∧
    (∀ w : Fibre,
      ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm w : Fibre) =
        (retainedMovingPhysicalVerticalFrame W forward u F a w : Fibre)) ∧
    ∀ {ωphys : SmoothTwoForm I Target} (hω : ωphys.IsNondegenerate),
      (hω.symplecticFormAt (S.tube (z,0))).transport
        (S.tube_frame z 0 (mem_ball_self S.radius_pos)).toLinearEquiv =
        (hω.symplecticFormAt (u a)).transport
          (retainedMovingPhysicalVerticalFrame W forward u F a).symm.toLinearEquiv := by
  dsimp only
  intro hRead
  let v := planarGaugePullbackCenter W forward u
  let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix)
  let q := continuationPhysicalReadout W T.smoothReadout
  let a := (stripParameter z.1,chordParameter z.2)
  let Γ (x : Fibre) := S.tube (z,x)
  have h₀ : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  obtain ⟨hc,hF⟩ := retainedMovingPhysicalVerticalFrame_readout W forward u F T c a
  have hCenter : Γ 0 = u a :=
    (incl).isSmoothEmbedding.isEmbedding.injective ((hRead 0 h₀).symm.trans hc)
  have hΓ₀ : ContMDiffOn 𝓘(ℝ, Fibre) I ∞ Γ (ball 0 S.radius) :=
    S.tube_smooth.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff.contMDiffOn
      (fun x hx ↦ ⟨hz,hx⟩)
  have hΓ : MDifferentiableAt 𝓘(ℝ,Fibre) I Γ 0 :=
    ((hΓ₀ 0 h₀).contMDiffAt (isOpen_ball.mem_nhds h₀)).mdifferentiableAt (by simp)
  have hEq : (fun x ↦ q (χ a,x)) =ᶠ[𝓝 (0 : Fibre)] incl ∘ Γ :=
    mem_of_superset (isOpen_ball.mem_nhds h₀) (fun x hx ↦ hRead x hx)
  have hQ₀ := ((contDiff_continuationPhysicalReadout W T.readout_smooth).differentiable
    (by simp) (χ a,0)).hasFDerivAt.comp (0 : Fibre) (hasFDerivAt_prodMk_right (χ a) 0)
  have hQ := hQ₀.congr_of_eventuallyEq hEq.symm
  have hD := mfderiv_comp (0 : Fibre) ((incl).contMDiff.mdifferentiableAt (by simp) (x := Γ 0)) hΓ
  rw [mfderiv_eq_fderiv] at hD
  have hh : vertical q (χ a,0) = (mfderiv I 𝓘(ℝ,A) incl (Γ 0)).comp
    (mfderiv 𝓘(ℝ,Fibre) I Γ 0) := hQ.fderiv.symm.trans hD
  have hFrame (w : Fibre) :
      ((S.tube_frame z 0 h₀).symm w : Fibre) =
        (retainedMovingPhysicalVerticalFrame W forward u F a w : Fibre) := by
    let V₀ : Fibre := (S.tube_frame z 0 h₀).symm w
    let e : Fibre := retainedMovingPhysicalVerticalFrame W forward u F a w
    let L (y : Target) (x : Fibre) : A := mfderiv I 𝓘(ℝ,A) incl y x
    have hV₀ : V₀ = mfderiv 𝓘(ℝ,Fibre) I Γ 0 w := S.tube_frame_symm z 0 h₀ w
    have hd := congrArg (fun f : Fibre →L[ℝ] A ↦ f w) hh
    change vertical q (χ a,(0 : Fibre)) w = L (Γ 0) (mfderiv 𝓘(ℝ,Fibre) I Γ 0 w) at hd
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u a)
    change L (u a) V₀ = L (u a) e
    calc
      _ = L (Γ 0) (mfderiv 𝓘(ℝ,Fibre) I Γ 0 w) :=
        congrArg₂ L hCenter.symm hV₀
      _ = vertical q (χ a,(0 : Fibre)) w := hd.symm
      _ = _ := hF w
  refine ⟨hCenter,hFrame,?_⟩
  intro ωphys hω
  let X := S.tube_frame z 0 h₀
  let Y := retainedMovingPhysicalVerticalFrame W forward u F a
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro ξ
  apply LinearMap.ext
  intro η
  change ((hω.symplecticFormAt (Γ 0)).transport X.toLinearEquiv) ξ η =
    ((hω.symplecticFormAt (u a)).transport Y.symm.toLinearEquiv) ξ η
  rw [SymplecticForm.transport_apply,SymplecticForm.transport_apply]
  change hω.symplecticFormAt (Γ 0) (X.symm ξ) (X.symm η) =
    hω.symplecticFormAt (u a) (Y ξ) (Y η)
  erw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  let e (p : Target) (v w : Fibre) : ℝ  := ωphys.eval₂ p v w
  change e (Γ 0) (X.symm ξ) (X.symm η) = e (u a) (Y ξ) (Y η)
  calc
    _ = e (Γ 0) (Y ξ) (Y η) := congrArg₂ (e (Γ 0)) (hFrame ξ) (hFrame η)
    _ = _ := congrArg (fun p ↦ e p (Y ξ) (Y η)) hCenter

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm
