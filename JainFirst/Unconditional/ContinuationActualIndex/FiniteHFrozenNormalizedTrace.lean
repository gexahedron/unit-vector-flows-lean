module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenPhysicalFrameShear
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents

/-! The two original endpoint planes, read through the same actual finite-H
shear, are the tangents of the literal retained endpoint branes. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 ContinuationRemovable JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  NativeInterface.V2 Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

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
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "edgeTime" b:max => ite (b = true) chordFinish chordStart

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The selected raw trace uses the original embedded points and the very same
F. Its normalized plane is the full physical tangent in the frozen frame. -/
theorem finiteH_frozenNormalizedPlanes_tangentAt
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ)) (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    (hEnd : ∀ d (t : ChordInterval), u (face d,t) = u (face d,chordStart))
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀) (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
    (lo hi : BraneData I Target)
    (hLo : ∀ d, (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordStart))) = lo)
    (hHi : ∀ d, (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordFinish))) = hi) :
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u a) :=
      ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    let x (d : Bool) := u (face d,chordStart)
    let κ (d : Bool) := compactClock forward T (face d)
    let gain (d : Bool) := κ d *
      selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let Q (d b : Bool) : Submodule ℝ Fibre := if b = true then
      (mfderiv I₁ I j₁ (hv₁ (face d)).choose).range.comap
        (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
      else (mfderiv I₀ I j₀ (hv₀ (face d)).choose).range.comap
        (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
    ∀ d b (w : Fibre), w ∈ continuationIndexNormalizedEndPlanes Q gain d b ↔
      (if b = true then hi else lo).TangentAt (x d) (E (face d,chordStart) w) := by
  intro E x κ gain Q
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u v hvRead
  have hShear := finiteH_frozenPhysicalFrame_comp_shear W forward T τ hτ u v hvRead F hRot hEnd
  have hGauge (a : Square) :
      planarGaugeDiffeomorph (D := D) W (τ a) (v a) = u a := hPush a
  have readSide {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [TopologicalSpace H] {K : ModelWithCorners ℝ B H} [K.Boundaryless]
      [TopologicalSpace N] [ChartedSpace H N] [IsManifold K ∞ N]
      (j : SmoothEmbedding K I ∞ N Target) (a : Square) (y : N) (hy : j y = v a)
      (Bend : BraneData I Target)
      (hBend : (cobordismFixedBoundary_embeddingBrane j).continuationGaugeImage
        (planarGaugeDiffeomorph (D := D) W (τ a)) = Bend)
      (w : Fibre) :
      w ∈ (mfderiv K I j y).range.comap (F.frame a).toContinuousLinearMap.toLinearMap ↔
        Bend.TangentAt (u a) (E a w) := by
    let Br := cobordismFixedBoundary_embeddingBrane j
    let m := planarGaugeDiffeomorph (D := D) W (τ a)
    let L : Fibre ≃L[ℝ] Fibre := m.mfderivToContinuousLinearEquiv (by simp) (v a)
    let _ : IsManifold Br.model ∞ Br.carrier := inferInstanceAs (IsManifold K ∞ N)
    have hBr : ContMDiff Br.model I ∞ Br.embedding := j.contMDiff
    have hh := Br.tangentAt_continuationGaugeImage hBr m (v a) (L (F.frame a w))
    change (Br.continuationGaugeImage m).TangentAt (m (v a)) (L (F.frame a w)) ↔
      Br.TangentAt (v a) (L.symm (L (F.frame a w))) at hh
    rw [L.symm_apply_apply, show m (v a) = u a from hGauge a,
      show Br.continuationGaugeImage m = Bend from hBend] at hh
    exact (terminalRange_iff_originalEmbeddedTangent j y (v a) hy (F.frame a) _ rfl w).trans hh.symm
  have hRaw (d b : Bool) (w : Fibre) : w ∈ Q d b ↔
      (if b = true then hi else lo).TangentAt (u (face d,edgeTime b))
        (E (face d,edgeTime b) w) := by
    cases b
    · exact readSide j₀ (face d,chordStart) (hv₀ (face d)).choose
        (hv₀ (face d)).choose_spec lo (hLo d) w
    · exact readSide j₁ (face d,chordFinish) (hv₁ (face d)).choose
        (hv₁ (face d)).choose_spec hi (hHi d) w
  intro d b w
  let t : ChordInterval := edgeTime b
  let S := continuationIndexFibreShear (D := D) ((t : ℝ) * gain d)
  have ht : (t : ℝ) = if b = true then (1 : ℝ) else 0 := by cases b <;> rfl
  change continuationIndexFibreShear (D := D) ((if b = true then 1 else 0) * gain d) w ∈ Q d b ↔ _
  rw [← ht]
  exact (hRaw d b (S w)).trans
    (congrArg₂ (fun (p : Target) (w' : Fibre) ↦ (if b = true then hi else lo).TangentAt p w')
      (hEnd d t) (hShear d t w)).to_iff

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenNormalizedPlanes_tangentAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_frozenNormalizedPlanes_tangentAt

end JainFirst.Unconditional.ContinuationActualIndex
