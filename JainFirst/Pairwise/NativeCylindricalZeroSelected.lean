module

public import JainFirst.Pairwise.NativeCylindricalZeroRecovery
public import JainFirst.Pairwise.NativeCylindricalIsolatedIndex

/-!
# Native recovery for the exact cylindrical family selection

The certified physical translation jet of every nonstationary centre
supplies the reference L² estimate. Both original Lagrangian embeddings
supply the boundary bootstrap. Thus the local recovery premise in the
isolated-to-index-one criterion is proved for the exact section chosen
by the existing family certificate; no section, weight, frame or datum
is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 GraphTrace NativeInterface.V2 Unconditional.CrossBlock
  NativeCylindricalIsolated NativeCylindricalRigid

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

local instance zeroSelectedExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Every small zero of every certified nonstationary selected section
has its original smooth finite-energy native strip, at the same weight. -/
theorem selectedLocalRecovery
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hLag₀ : (hσ).IsLagrangianEmbedding I₀ (j₀ : N₀ → (Xₘ D)))
    (hLag₁ : (hσ).IsLagrangianEmbedding I₁ (j₁ : N₁ → (Xₘ D)))
    {δ : ℝ} (hδ : 0 < δ) :
    SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ := by
  intro input output u hn C hC
  obtain ⟨orbit, _, hRaw, _⟩ := hC.physicalSlice hn
  exact exists_open_native_recovery u
    (family D j₀ j₁ hRange₀ hRange₁ selection u).frame
    (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) C
    hRange₀ hRange₁ hZero hδ hσ hLag₀ hLag₁ orbit hRaw

/-- The cylindrical isolated-to-index-one implication with the local
native recovery premise discharged geometrically. -/
theorem selected_index_one_of_isolated
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hLag₀ : (hσ).IsLagrangianEmbedding I₀ (j₀ : N₀ → (Xₘ D)))
    (hLag₁ : (hσ).IsLagrangianEmbedding I₁ (j₁ : N₁ → (Xₘ D)))
    {δ : ℝ} (hδ : 0 < δ)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hn : u.Nonstationary)
    (hReg : LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u)
    (hIsolated : IsOpen ({stripPoint A input output ⟨u,hn⟩} :
      Set (Floer.StripModuli input output))) :
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1 :=
  selected_index_one_of_isolated_of_localRecovery D j₀ j₁ hRange₀ hRange₁ selection hδ
    (selectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection hZero hLag₀ hLag₁ hδ)
    u hn hReg hIsolated

/-- At the original regular cylindrical member, the paper's full-index-one
rigid strips are exactly the isolated points of the native quotient. -/
theorem selected_isolated_iff_index_one
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hLag₀ : (hσ).IsLagrangianEmbedding I₀ (j₀ : N₀ → (Xₘ D)))
    (hLag₁ : (hσ).IsLagrangianEmbedding I₁ (j₁ : N₁ → (Xₘ D)))
    (hηr : η ≤ r) {δ : ℝ}
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hn : u.Nonstationary) :
    IsOpen ({stripPoint A input output ⟨u,hn⟩} : Set (Floer.StripModuli input output)) ↔
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1 :=
  selected_isolated_iff_index_one_of_localRecovery D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg
    (selectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection hZero hLag₀ hLag₁ hReg.1) u hn

end JainFirst.Pairwise.NativeCylindricalZero
