module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingRotationCertificateBridge
public import JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! The selected original raw trace planes are Lagrangian in the same fixed
symplectic fibre as the compact principal, all the way to both full ends. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Use the same original inverse-center frame and both actual stationary
raw brane embeddings: the interior trace and the two frozen full-end
traces are Lagrangian for the same midpoint form. No asymptotics is used. -/
theorem finiteH_fixedRawTracePlanes_lagrangian
    (v : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (hRot : MovingFrameRotationData v F) (hω : (ωE).IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hv₀ : ∀ s, v (s, chordStart) ∈ range j₀)
    (hv₁ : ∀ s, v (s, chordFinish) ∈ range j₁) :
    let face (d : Bool) := if d = true then chordFinish else chordStart
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁
    let plane (s : ChordInterval) (b : Bool) : Submodule ℝ Fibre :=
      if b = true then
        (mfderiv I₁ I j₁ (hv₁ s).choose).range.comap
          (F.frame (s, chordFinish)).toContinuousLinearMap.toLinearMap
      else
        (mfderiv I₀ I j₀ (hv₀ s).choose).range.comap
          (F.frame (s, chordStart)).toContinuousLinearMap.toLinearMap
    let σ := hω.symplecticFormAt (v (mid, mid))
    (∀ b s, σ.IsLagrangian (P b s)) ∧ ∀ d b, σ.IsLagrangian (plane (face d) b) := by
  intro face P plane σ
  let vₚ : C(Square, ℂ) := ⟨fun p ↦ (v p).1.1, v.continuous.fst.fst⟩
  let v₀ : C(Square, UnitSphere) := ⟨fun p ↦ (v p).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun p ↦ (v p).1.2.2, v.continuous.fst.snd.snd⟩
  let vD : C(Square, D → UnitSphere) := ⟨fun p ↦ (v p).2, v.continuous.snd⟩
  obtain ⟨T₀, T₁, Td, _, _, _, hMat⟩ := movingFrameRotationData_readMixedStageMatrix v F hRot
  let G := mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td
  have hFrame (a : Square) (y : Fibre) : (F.frame a y : Fibre) = (G.frame a y : Fibre) := by
    let L := mfderiv I 𝓘(ℝ, Ambient) incl (v a)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v a)
    change L (F.frame a y) = L (G.frame a y)
    calc
      _ = F.matrix a y := (F.matrix_eq a y).symm
      _ = G.matrix a y := DFunLike.congr_fun (hMat a) y
      _ = _ := G.matrix_eq a y
  have hArea (a : Square) (x y : Fibre) :
      (ωE).eval₂ (v a) (F.frame a x) (F.frame a y) = (ωE).eval₂ (v (mid, mid)) x y := by
    rw [hFrame a x, hFrame a y]
    exact mixedStageCobordismRelativeProductRotationFrame_area D vₚ v₀ v₁ vD T₀ T₁ Td a x y
  have hSide (s : ChordInterval) (b : Bool) : σ.IsLagrangian (plane s b) := by
    cases b
    · change σ.IsLagrangian ((mfderiv I₀ I j₀ (hv₀ s).choose).range.comap
          (F.frame (s, chordStart)).toContinuousLinearMap.toLinearMap)
      exact cobordismFixedBoundary_commonTracePlane_isLagrangian hω F hArea j₀ hj₀
        (s, chordStart) (hv₀ s).choose (hv₀ s).choose_spec
    · change σ.IsLagrangian ((mfderiv I₁ I j₁ (hv₁ s).choose).range.comap
          (F.frame (s, chordFinish)).toContinuousLinearMap.toLinearMap)
      exact cobordismFixedBoundary_commonTracePlane_isLagrangian hω F hArea j₁ hj₁
        (s, chordFinish) (hv₁ s).choose (hv₁ s).choose_spec
  constructor
  · intro b s
    exact hSide (stripParameter s) b
  · intro d b
    exact hSide (face d) b

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedRawTracePlanes_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedRawTracePlanes_lagrangian

end JainFirst.Unconditional.ContinuationActualIndex
