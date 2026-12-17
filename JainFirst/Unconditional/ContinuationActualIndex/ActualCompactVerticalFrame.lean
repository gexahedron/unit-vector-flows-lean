module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameCore
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The same exact tapered physical frame is retained at every point of
its original compactified square, not just on the two limiting faces. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 8500000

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
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Exact compact readout of the displayed original moving tube and its
whole vertical tangent frame. At finite and frozen points this produces
the same coefficients with no replacement tube or source clock. -/
theorem retainedMovingPhysicalVerticalFrame_readout
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (u : C(Square, Target))
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (a : Square) :
    let v := planarGaugePullbackCenter W forward u
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
    let q := continuationPhysicalReadout W T.smoothReadout
    q (χ a,(0 : Fibre)) = i (u a) ∧
      ∀ w : Fibre, vertical q (χ a,(0 : Fibre)) w =
        mfderiv I 𝓘(ℝ,A) i (u a) (retainedMovingPhysicalVerticalFrame W forward u F a w) := by
  dsimp only
  let v := planarGaugePullbackCenter W forward u
  let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
  let q := continuationPhysicalReadout W T.smoothReadout
  let m := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward a)
  have hc : m (v a) = u a := planarGaugePullbackCenter_push W forward u a
  obtain ⟨_, hQ⟩ := continuationPhysicalReadout_centerFiniteDomain W forward F T c a
  have hCentre : q (χ a,(0 : Fibre)) = i (u a) := hQ.trans (congrArg i hc)
  refine ⟨hCentre,?_⟩
  let f := cobordismFixedBoundaryFeature i v F.matrix a
  let mA : A → A := planarGaugeAmbientMotion (D := D) W (taperedGaugeClock forward a)
  have hA : ContDiff ℝ ∞ mA :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hRawVal : T.smoothReadout (f,0) = i (v a) := by
    calc
      _ = i (T.tube (a,0)) := (T.exact_readout a 0 (mem_ball_self T.radius_pos)).symm
      _ = _ := congrArg i (T.center_eq a)
  have hRaw := hasFDerivAt_fiberDerivative T.smoothReadout
    (T.readout_smooth.differentiable (by simp) (f,0))
  have hQ := hasFDerivAt_fiberDerivative q
    ((contDiff_continuationPhysicalReadout W T.readout_smooth).differentiable (by simp) (χ a,0))
  have hChain := (hA.differentiable (by simp) (T.smoothReadout (f,0))).hasFDerivAt.comp
    (0 : Fibre) hRaw
  have hDerivative : vertical q (χ a, (0 : Fibre)) =
      (fderiv ℝ mA (i (v a))).comp (F.matrix a) := by
    have h : vertical q (χ a,(0 : Fibre)) =
        (fderiv ℝ mA (T.smoothReadout (f,0))).comp (fiberDerivative T.smoothReadout (f,0)) :=
      hQ.unique hChain
    rw [hRawVal] at h
    exact h.trans (congrArg ((fderiv ℝ mA (i (v a))).comp) (T.center_deriv a))
  intro y
  let w : Fibre := F.frame a y
  have hma : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) mA (i (v a)) :=
    (hA.differentiable (by simp) _).mdifferentiableAt
  have hm : MDifferentiableAt I I (m : Target → Target) (v a) :=
    m.contMDiff.mdifferentiableAt (by simp)
  have hi := (i).contMDiff.mdifferentiableAt (by simp) (x := v a)
  have hi' := (i).contMDiff.mdifferentiableAt (by simp) (x := m (v a))
  have hComp : mA ∘ (i : Target → A) = (i : Target → A) ∘ m :=
    funext fun p ↦ planarGaugeAmbientMotion_inclusion W (taperedGaugeClock forward a) p
  have hLeft := mfderiv_comp_apply (v a) hma hi w
  have hRight := mfderiv_comp_apply (v a) hi' hm w
  rw [hComp,mfderiv_eq_fderiv] at hLeft
  have hE : (retainedMovingPhysicalVerticalFrame W forward u F a y : Fibre) =
      mfderiv I I m (v a) w :=
    retainedMovingPhysicalVerticalFrame_apply W forward u F a y
  let Z : Fibre := retainedMovingPhysicalVerticalFrame W forward u F a y
  let L (p : Target) (x : Fibre) : A := mfderiv I 𝓘(ℝ,A) i p x
  have hVert : L (m (v a)) (mfderiv I I m (v a) w) = L (m (v a)) Z :=
    congrArg (L (m (v a))) hE.symm
  have hBase : L (m (v a)) Z = L (u a) Z :=
    congrArg (fun p : Target ↦ L p Z) hc
  calc
    _ = fderiv ℝ mA (i (v a)) (F.matrix a y) := DFunLike.congr_fun hDerivative y
    _ = L (m (v a)) (mfderiv I I m (v a) w) := by
      rw [F.matrix_eq]
      exact hLeft.symm.trans hRight
    _ = _ := hVert.trans hBase

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_readout
