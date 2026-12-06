module

public import JainFirst.Pairwise.NativeCylindricalZeroRegularity
public import JainFirst.Pairwise.NativeCylindricalZeroEnergy
import all JainFirst.Floer.StripCore

/-!
# Every nearby cylindrical completed zero is an original native strip

The weak-zero boundary bootstrap and the pre-Strip energy argument are
assembled for the same retained section. The recovered map is literally
`C.S.map b`, with every point of the two original chord paths and both
original brane supports. The half-dimensions are derived from the actual
Lagrangian embeddings at the centre's boundary points.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance zeroRecoveryExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁) {δ : ℝ}
  (C : CobordismFixedBoundarySpatialSectionData A T δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))

local notation "Planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁

/-- Construct the native finite-energy strip of every zero in the same
explicit open region, with equality of the literal full physical map. -/
theorem exists_nativeStrip_of_zero
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hδ : 0 < δ)
    (hσ : form.IsNondegenerate)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → M))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → M))
    (orbit : StripW1p δ Planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    (b : StripW1p δ Planes 4) (hb : b ∈ region C) (hz : C.sectionMap b = 0) :
    ∃ v : Strip A input output, v.map = C.S.map b := by
  have hdim₀ : 2 * Module.finrank ℝ B₀ = Module.finrank ℝ E :=
    hLag₀.isLagrangianMap.two_mul_finrank
      (j₀.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (h₀ chordStart).choose)
  have hdim₁ : 2 * Module.finrank ℝ B₁ = Module.finrank ℝ E :=
    hLag₁.isLagrangianMap.two_mul_finrank
      (j₁.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (h₁ chordStart).choose)
  obtain ⟨hξ, hMap, _, _, hEq⟩ :=
    zero_regular u F h₀ h₁ C hZero hδ.le hσ hLag₀ hLag₁ hdim₀ hdim₁ b hb hz
  obtain ⟨hLower, hUpper⟩ := full_boundaries u F h₀ h₁ C hRange₀ hRange₁ hδ.le b hb
  let v : Strip A input output :=
    { map := C.S.map b
      atOutput := fun t ↦ (full_ends u F C b t).1
      atInput := fun t ↦ (full_ends u F C b t).2
      atLower := hLower
      atUpper := hUpper
      smooth := hMap
      equation := hEq
      finiteEnergy := finiteEnergy_of_regular u F C hZero hδ orbit hRaw b hb hξ hMap hEq }
  exact ⟨v, rfl⟩

/-- One genuine open neighbourhood of the unchanged centre recovers
every zero of its original section as an original native strip. -/
theorem exists_open_native_recovery
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hδ : 0 < δ)
    (hσ : form.IsNondegenerate)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → M))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → M))
    (orbit : StripW1p δ Planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0)))) :
    ∃ N : Set (StripW1p δ Planes 4), IsOpen N ∧ (0 : StripW1p δ Planes 4) ∈ N ∧
      N ⊆ C.S.region ∧ ∀ b ∈ N, C.sectionMap b = 0 →
        ∃ v : Strip A input output, v.map = C.S.map b :=
  ⟨region C, region_open C, zero_mem_region C, region_subset C,
    exists_nativeStrip_of_zero u F h₀ h₁ C hRange₀ hRange₁ hZero hδ hσ hLag₀ hLag₁ orbit hRaw⟩

end JainFirst.Pairwise.NativeCylindricalZero
