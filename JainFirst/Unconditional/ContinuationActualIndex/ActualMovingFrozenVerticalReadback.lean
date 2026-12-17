module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenFeatureDomain
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactVerticalFrame
import all JainFirst.Floer.StripDomain

/-! The actual frozen feature retains the same original physical displacement frame. -/

@[expose] public noncomputable section

open Filter Function Set Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => (Point × (ℝ × CobordismFixedBoundaryFeatures E A))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Read back the exact frozen frame at the original compact face,
including both edge times of the same stationary physical chord. -/
theorem retainedMovingFrozenVerticalFrame_readback
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (hM : ∀ t, F.matrix (face d,t) = F.matrix (face d,mid)) :
    let v := planarGaugePullbackCenter W forward u
    let q := continuationPhysicalReadout W T.smoothReadout
    let b (t : ℝ) : X := ((if d then 2 else -2,t),
      ((1-t)*movingBoundaryClock forward (face d),
        (t,(i (v (face d,chordParameter t)), F.matrix (face d,mid)))))
    ∀ t ∈ Width,
      Injective (vertical q (b t,(0 : E))) ∧ q (b t,0) = i x ∧
      ∀ w : E, vertical q (b t,(0 : E)) w =
        mfderiv I 𝓘(ℝ,A) i x (retainedMovingPhysicalVerticalFrame W forward u F
          (face d,chordParameter t) w) := by
  dsimp only
  intro t ht
  let v := planarGaugePullbackCenter W forward u
  let q := continuationPhysicalReadout W T.smoothReadout
  let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
  let b (t : ℝ) : X := ((if d then 2 else -2,t),
    ((1-t)*movingBoundaryClock forward (face d),
      (t,(i (v (face d,chordParameter t)), F.matrix (face d,mid)))))
  let k : Square := (face d,chordParameter t)
  let e := retainedMovingPhysicalVerticalFrame W forward u F k
  obtain ⟨hEq,hI,hAt⟩ := retainedMovingFrozenFeature_centerDomain hR W forward d c hc u x hFace F T hM t ht
  refine ⟨hI,hAt,?_⟩
  intro y
  have h := (retainedMovingPhysicalVerticalFrame_readout W forward u F T c k).2 y
  change vertical q (χ k,(0 : E)) y = mfderiv I 𝓘(ℝ,A) i (u k) (e y) at h
  change vertical q (b t,0) y = mfderiv I 𝓘(ℝ,A) i x (e y)
  change b t = χ k at hEq
  rw [hEq]
  exact h.trans (congrArg (fun p : Target ↦ mfderiv I 𝓘(ℝ,A) i p (e y)) (hFace _))

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingFrozenVerticalFrame_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingFrozenVerticalFrame_readback

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
