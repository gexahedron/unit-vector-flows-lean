module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState
public import JainFirst.NativeInterface.V2.Data

/-! The measured normalized end planes are the actual frozen native
brane tangents in the same physical chord-start frame. No auxiliary
end frames, strip charts, or cap classes are selected here. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2800000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D


local notation "edge" b => ite (b = true) (1 : ℝ) 0
local notation "face" d => ite (d = true) chordFinish chordStart
local notation "edgeT" b => ite (b = true) chordFinish chordStart
local notation "Y" n:max => EuclideanSpace ℂ (Fin n)

/-- Read the measured native frozen plane at either time edge through the
same original physical frame at the start of the entire stationary chord. -/
theorem retainedMovingMeasuredEndBoundary_iff_actualBraneTangent
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (hEnd : ∀ d t, u (face d,t) = u (face d,chordStart))
    (n : ℕ) (e : Fibre ≃L[ℝ] Y n)
    (Q : Bool → Bool → Submodule ℝ Fibre) (B : Bool → Bool → BraneData I Target)
    (hTrace : ∀ d b y, y ∈ Q d b ↔
      (B d b).TangentAt (u (face d,edgeT b))
        (retainedMovingPhysicalVerticalFrame W forward u F (face d,edgeT b) y)) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a =
      (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let κ (d : Bool) := movingBoundaryClock forward (face d)
    let x (d : Bool) := u (face d,chordStart)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let QE (d b : Bool) := (continuationIndexNormalizedEndPlanes Q gain d b).map e.toLinearMap
    ∀ d b y, y ∈ QE d b ↔ (B d b).TangentAt (x d)
      (retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart) (e.symm y)) := by
  dsimp only
  intro T₀ T₁ Td hCert hMat d b y
  let x := u (face d,chordStart)
  let κ := movingBoundaryClock forward (face d)
  let g := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
  let S := continuationIndexFibreShear (D := D) ((edge b)*g)
  let t : ChordInterval := edgeT b
  have ht : (t : ℝ) = edge b := by cases b <;> rfl
  have hNorm : (retainedMovingPhysicalVerticalFrame W forward u F (face d,t)
      (S (e.symm y)) : Fibre) =
      retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart) (e.symm y) := by
    have h := retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix
      W forward d u F x (hEnd d) t (e.symm y) T₀ T₁ Td hCert hMat
    change (retainedMovingPhysicalVerticalFrame W forward u F (face d,t)
      (continuationIndexFibreShear ((t : ℝ)*g) (e.symm y)) : Fibre) = _ at h
    rw [ht] at h
    exact h
  let L := continuationIndexNormalizedEndPlanes Q
    (fun d ↦ (movingBoundaryClock forward (face d)) * selectedPlanarProfileDerivative W
      (planarGaugeMotion W (-(movingBoundaryClock forward (face d))) (u (face d,chordStart))).1.1) d b
  change y ∈ L.map e.toLinearMap ↔ _
  have hMap : y ∈ L.map e.toLinearMap ↔ e.symm y ∈ L := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (e.symm_apply_apply z).symm ▸ hz
    · intro hy
      exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
  refine hMap.trans ?_
  change S (e.symm y) ∈ Q d b ↔ _
  refine (hTrace d b (S (e.symm y))).trans ?_
  exact (congrArg₂ (fun (x' : Target) (w : Fibre) ↦ (B d b).TangentAt x' w)
    (hEnd d t) hNorm).to_iff

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredEndBoundary_iff_actualBraneTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingMeasuredEndBoundary_iff_actualBraneTangent
