module

public import JainFirst.Unconditional.CrossBlock.TotalIndex
public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity

/-!
# The original identity continuation state index

The operator in these statements is the state derivative of the supplied
identity continuation section at the original weight.  Its identification
with the retained cylindrical operator is explicit: the original weighted
certificate then identifies its index with the full cylindrical index.

For a joint section on the same supplied tube, the physical identity
residual proves that operator equality.  No numerical index is inferred
from surjectivity alone, and no new chart, weight, frame or section is
selected.  In particular, a nonstationary identity solution has positive
index because the same certified weighted derivative has its nonzero
physical translation vector in its kernel.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.RelativeIdentityRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

variable (D : Type) [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "nativeForm" D:max =>
  (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (JainFirst.Floer.sphereProductForm D))
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Ambient D))
  (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Ambient D))
  {L₀ L₁ : Set (Ambient D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection
    D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)

variable {δ : ℝ}
  (C : CobordismFixedBoundarySpatialSectionData A
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)))
  (hC : MixedStageCobordismRelativeUniformWeightCertificate
    D j₀ j₁ u (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u)
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference C)

local notation "Target" D:max => StripLp (E := Fibre D) 4

section StateOperator

variable (L : StripW1p δ
  (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4 →L[ℝ] Target D)

include hC

/-- A state operator identified with the SAME original certified weighted
operator has its original full cylindrical index.  The equality premise
is an operator equality, not a supplied numerical index. -/
theorem stateIndex_eq_levelIndex
    (hId : L = C.linearization) :
    L.index = CrossBlock.levelIndex D j₀ j₁ hRange₀ hRange₁ selection u := by
  rw [hId]
  exact hC.index_eq_reference

/-- The literal state operator inherits Fredholmness from that same
weighted certificate at the unchanged weight. -/
theorem stateOperator_isFredholm
    (hId : L = C.linearization) :
    L.IsFredholm := by
  rw [hId]
  exact hC.fredholm

/-- Nonstationarity forces strictly positive index of the actual identity
state derivative.  Its certified physical translation vector is nonzero
and lies in its kernel; surjectivity then identifies index and kernel
dimension. -/
theorem stateIndex_pos_of_nonstationary
    (hId : L = C.linearization)
    (hOnto : Surjective L) (hNonstationary : u.Nonstationary) :
    0 < L.index := by
  rw [stateIndex_eq_levelIndex D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId]
  apply CrossBlock.levelIndex_pos_of_regular_nonstationary
    D j₀ j₁ hRange₀ hRange₁ selection u
    (δ := δ) _ hNonstationary
  refine ⟨C, hC, ?_⟩
  simpa only [hId] using hOnto

/-- A regular identity solution with zero actual state index is stationary.
No assertion about a reference index is substituted for the stated zero
index of L. -/
theorem not_nonstationary_of_stateIndex_zero
    (hId : L = C.linearization)
    (hOnto : Surjective L) (hIndex : L.index = 0) :
    ¬ u.Nonstationary := by
  intro hNonstationary
  have hPositive := stateIndex_pos_of_nonstationary
    D j₀ j₁ hRange₀ hRange₁ selection u C hC L hId hOnto hNonstationary
  rw [hIndex] at hPositive
  exact (lt_irrefl (0 : ℤ)) hPositive

end StateOperator

variable (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  {Λ : Type}
  (Ψ : StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4 × Λ → StripLp (E := Fibre D) 4)
  (c : Λ)
  {U : Set (StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4)}
  (hU : IsOpen U)
  (h0 : (0 : StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)) 4) ∈ U)
  (hΨ : ContinuousOn (fun x ↦ Ψ (x, c)) U)
  (hIdentity : ∀ x ∈ C.S.core ∩ U, (Ψ (x, c) : Point → Fibre D) =ᵐ[μ] fun z ↦
    Real.exp (δ * |z.1|) • C.S.frame x z
      (continuationNativeResidual (ContinuationData.ofStripData A) (C.S.map x) z))

include hC hZero hU h0 hΨ hIdentity

/-- The physical off-shell identity readout of the original joint section
derives its exact state-operator equality and hence its full original
index.  No state derivative, Fredholm or index premise is added. -/
theorem identitySlice_index_eq_levelIndex :
    (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).index =
      CrossBlock.levelIndex D j₀ j₁ hRange₀ hRange₁ selection u := by
  apply stateIndex_eq_levelIndex D j₀ j₁ hRange₀ hRange₁ selection u C hC
  exact identitySlice_fderiv_eq_certifiedLinearization u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u) hZero C Ψ c hU h0 hΨ hIdentity

/-- The actual joint identity section's state derivative is Fredholm on
the retained completion because its physical residual identifies it with
the original certified operator. -/
theorem identitySlice_isFredholm :
    (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).IsFredholm := by
  apply stateOperator_isFredholm D j₀ j₁ hRange₀ hRange₁ selection u C hC
  exact identitySlice_fderiv_eq_certifiedLinearization u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u) hZero C Ψ c hU h0 hΨ hIdentity

/-- At every nonstationary native identity solution, an onto state
derivative of this SAME joint section has positive Fredholm index. -/
theorem identitySlice_index_pos_of_nonstationary
    (hOnto : Surjective (fderiv ℝ (fun x ↦ Ψ (x, c)) 0))
    (hNonstationary : u.Nonstationary) :
    0 < (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).index := by
  apply stateIndex_pos_of_nonstationary D j₀ j₁ hRange₀ hRange₁ selection u C hC
    _ _ hOnto hNonstationary
  exact identitySlice_fderiv_eq_certifiedLinearization u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u) hZero C Ψ c hU h0 hΨ hIdentity

/-- Zero actual identity-state index and the original regularity exclude
every nonstationary strip in this full native fibre. -/
theorem identitySlice_not_nonstationary_of_index_zero
    (hOnto : Surjective (fderiv ℝ (fun x ↦ Ψ (x, c)) 0))
    (hIndex : (fderiv ℝ (fun x ↦ Ψ (x, c)) 0).index = 0) :
    ¬ u.Nonstationary := by
  apply not_nonstationary_of_stateIndex_zero D j₀ j₁ hRange₀ hRange₁ selection u C hC
    _ _ hOnto hIndex
  exact identitySlice_fderiv_eq_certifiedLinearization u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u) hZero C Ψ c hU h0 hΨ hIdentity

end JainFirst.Unconditional.ContinuationIdentityFace
