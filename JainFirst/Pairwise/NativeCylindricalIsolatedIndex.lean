module

public import JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice
public import JainFirst.Pairwise.NativeCylindricalRigidIsolation
public import JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.StripCore

/-!
# Identifying every isolated cylindrical orbit with full index one

The carrier is the original native nonstationary translation quotient.
Its isolated points are characterized by the full Fredholm index of the
same physical-family selection, at its original positive weight.

This intermediate file states the geometric local-zero recovery input
explicitly.  In contrast to a representation hypothesis on an individual
zero, it requires recovery of every zero in an open neighbourhood of each
centre.  The geometric specialization discharges this input separately.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalIsolated

open Floer Floer.V4 Floer.SplitProduct GraphTrace NativeInterface.V2
  Unconditional.CrossBlock NativeCylindricalRigid

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance isolatedIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
  (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "family[" u "]" => family D j₀ j₁ hRange₀ hRange₁ selection u
local notation "planes[" u "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ (Floer.Strip.map u)
  (CobordismFixedBoundaryAmbientFrame.frame
    (MixedStageCobordismRelativeUniformStripFamily.frame (family[u])))
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
local notation "m[" u "]" => levelIndex D j₀ j₁ hRange₀ hRange₁ selection u

/-- Full local recovery at every nonstationary selected strip, at the same
datum, tube, trace planes, weight and full chord endpoints.  This is a
local property of the original section, with no change of its operator. -/
def SelectedLocalRecovery (δ : ℝ) : Prop :=
  ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output), u.Nonstationary →
    ∀
    (C : CobordismFixedBoundarySpatialSectionData A (family[u]).tube δ planes[u]),
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u (family[u]).frame
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      (family[u]).reference C →
    ∃ N : Set (StripW1p δ planes[u] 4), IsOpen N ∧ (0 : StripW1p δ planes[u] 4) ∈ N ∧
      N ⊆ C.S.region ∧ ∀ b ∈ N, C.sectionMap b = 0 →
        ∃ v : Strip A input output, v.map = C.S.map b

/-- Isolation in the original quotient forces full index one for the
same certified selected section, once its local weak zeros are recovered. -/
theorem selected_index_one_of_isolated_of_localRecovery
    {δ : ℝ} (hδ : 0 < δ)
    (hRecovery : SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hn : u.Nonstationary)
    (hReg : LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u)
    (hIsolated : IsOpen ({stripPoint A input output ⟨u, hn⟩} :
      Set (Floer.StripModuli input output))) : m[u] = 1 := by
  obtain ⟨C, hC, hOnto⟩ := hReg
  obtain ⟨orbit, _, hRaw, hNe, _, hReal, _⟩ := hC.physicalSlice hn
  have hKernel : C.linearization orbit = 0 := hReal.2.1
  obtain ⟨N, hN, hN₀, hNregion, hRecover⟩ := hRecovery u hn C hC
  have hOne := index_one_of_isolated_of_localRecovery u C hδ.le hn hC.section_zero
    hC.derivative hC.fredholm hOnto orbit hNe hRaw hKernel N hN hN₀ hNregion hRecover hIsolated
  exact hC.index_eq_reference.symm.trans hOne

/-- At a regular selected cylindrical member, isolated native orbits are
exactly the full-index-one orbits, with no extra energy or class filter. -/
theorem selected_isolated_iff_index_one_of_localRecovery
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hRecovery : SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hn : u.Nonstationary) :
    IsOpen ({stripPoint A input output ⟨u, hn⟩} : Set (Floer.StripModuli input output)) ↔
      m[u] = 1 :=
  ⟨selected_index_one_of_isolated_of_localRecovery D j₀ j₁ hRange₀ hRange₁ selection
      hReg.1 hRecovery u hn (hReg.2.2 u),
    allStripsRegular_indexOne_isolated D j₀ j₁ hRange₀ hRange₁ selection hZero hηr hReg u hn⟩


end JainFirst.Pairwise.NativeCylindricalIsolated
