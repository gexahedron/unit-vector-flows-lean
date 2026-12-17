module

public import JainFirst.Unconditional.CrossBlock.Compactness.LocalBubble
public import JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction
public import JainFirst.Unconditional.CrossBlock.Mass.Literal

/-!
# The confined compactness statements on the fixed cylinder

Package P9 of the confined compactness plan (`research/agents/cross_block_bubbles/compactness/PLAN.md`, section
"P9"). The general confined local first bubble `confinedLocalBubble` (package P4) and the general confined chain
extraction `confinedChainExtraction` (package P8) are instantiated on the fixed cylinder
`CobordismFixedBoundaryAmbient (D → UnitSphere)` with its own ambient inclusion
`cobordismFixedBoundary_fullAmbientInclusion D` as the embedding:

* `cobordismFixedBoundary_fullAmbientInclusion_isometry`: the full ambient inclusion (identity of `ℂ` times the two
  round sphere inclusions times the finite sphere-product inclusion) is an isometry for the product metrics;
* `cylindricalLocalBubble_of_datum`: the statement `CylindricalLocalBubble D A L₀ L₁ K` of
  `Mass/Reduction.lean`, for a datum with zero Hamiltonian, Lagrangian embeddings of the two labels and closed
  labels — the hypotheses of the accepted fixed-cylinder selection theorem;
* `cylindricalChainExtraction_of_datum`: the statement `CylindricalChainExtraction D A L₀ L₁ K` of
  `Mass/Reduction.lean`, under the same hypotheses plus finitely many chords transverse at their points — again
  hypotheses of the accepted selection theorem; the chord-wise transversality is converted to the pointwise
  transversality of `confinedChainExtraction` through the constant chord at an intersection point
  (`pointwise_transverse_of_chord_transverse`);
* `cylindricalLocalBubble_literal`, `cylindricalChainExtraction_literal`: the same statements for the literal
  product labels `cobordismFixedBoundaryLower profile (range P)` and `cobordismFixedBoundaryUpper hR (range Q)`,
  from the hypotheses of `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc` (zero Hamiltonian,
  closed `range P` and `range Q`, Lagrangian factor maps, and for the chain its finite transverse chords, verbatim).
  The Lagrangian embeddings of the literal supports and the closedness of both labels are derived here
  (`isClosed_cobordismFixedBoundaryLower`, the closed cylindrical trace). These are the `hBubble` and `hChain` inputs
  of `exists_retained_chain_two_pi_literal` and `profileBubbleMass_literal` (`Mass/Literal.lean`); the corollaries
  are in `MassClosed.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace StripCompactness

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

local instance confinedCylinderExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The full ambient inclusion of the cylinder is an isometry.** It is the identity of `ℂ`, times the two round
sphere inclusions, times the finite sphere-product inclusion, and each factor is an isometry for the product
(supremum) metrics. -/
theorem cobordismFixedBoundary_fullAmbientInclusion_isometry :
    Isometry (cobordismFixedBoundary_fullAmbientInclusion D) := by
  have h : ⇑(cobordismFixedBoundary_fullAmbientInclusion D) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion D) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  rw [h]
  exact (isometry_id.prodMap (isometry_subtype_coe.prodMap isometry_subtype_coe)).prodMap
    (sphereProductInclusion_isometry D)

section Datum

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **The local first bubble on the fixed cylinder** (`CylindricalLocalBubble`, Mass/Reduction.lean), for a datum
with zero Hamiltonian and closed Lagrangian embedded labels: the confined local first bubble `confinedLocalBubble`
with the cylinder's own ambient inclusion as the embedding. -/
theorem cylindricalLocalBubble_of_datum (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
    (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D)) {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀)
    (hRange₁ : range j₁ = L₁) (A : StripData (nativeForm D)) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (K : Set (Xₘ D)) :
    CylindricalLocalBubble D A L₀ L₁ K := fun hK ↦
  confinedLocalBubble A (hω D) (cobordismFixedBoundary_fullAmbientInclusion_isometry D).isEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion hL₀ hL₁ hRange₀.symm hRange₁.symm
    hC₀ hC₁ hZero hK

/-- **Transversality at the chords gives pointwise transversality** (zero Hamiltonian): every intersection point
`j₀ a = j₁ b` of the two labels is the initial point of the constant chord there, so the chord-wise transversality
hypothesis of the accepted selection theorem gives the transversality hypothesis of `confinedChainExtraction`. -/
theorem pointwise_transverse_of_chord_transverse (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
    (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D)) {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀)
    (hRange₁ : range j₁ = L₁) (A : StripData (nativeForm D)) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) :
    ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ (Iₘ D) j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ (Iₘ D) j₁ b).toLinearMap) := by
  intro a b hab
  have hp : j₀ a ∈ L₀ ∩ L₁ :=
    ⟨hRange₀ ▸ mem_range_self a, hRange₁ ▸ (hab ▸ mem_range_self b)⟩
  exact hTrans (Native.Gluing.constantChord A hZero ⟨j₀ a, hp⟩) a b rfl hab.symm

/-- **The retained chain on the fixed cylinder** (`CylindricalChainExtraction`, Mass/Reduction.lean), for a datum
with zero Hamiltonian, closed Lagrangian embedded labels and finitely many chords, transverse at their points: the
confined chain extraction `confinedChainExtraction` with the cylinder's own ambient inclusion as the embedding. -/
theorem cylindricalChainExtraction_of_datum (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
    (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D)) {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀)
    (hRange₁ : range j₁ = L₁) (A : StripData (nativeForm D)) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) (K : Set (Xₘ D)) :
    CylindricalChainExtraction D A L₀ L₁ K := by
  intro hK input output v B hB hvK
  exact confinedChainExtraction A (hω D) (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero
    hFinite (pointwise_transverse_of_chord_transverse D j₀ j₁ hRange₀ hRange₁ A hZero hTrans) hK v hB hvK

end Datum

section Literal

variable {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {R : ℝ} (hR : 0 < R) [hRsmall : Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance confinedCylinderTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance confinedCylinderTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The literal upper label (the cylindrical trace times a closed `range Q`) is closed. -/
theorem isClosed_cobordismFixedBoundaryUpper_literal (hClosed₁ : IsClosed (range Q)) :
    IsClosed (cobordismFixedBoundaryUpper hR (range Q)) :=
  (isClosed_cylindricalTrace hR (by linarith [hRsmall.out])).prod hClosed₁

include hprofile in
/-- **The local first bubble on the literal cylindrical product.** For the literal labels
`cobordismFixedBoundaryLower profile (range P)` and `cobordismFixedBoundaryUpper hR (range Q)`, from the hypotheses of
the accepted selection theorem `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc` (zero
Hamiltonian, closed `range P` and `range Q`, Lagrangian factor maps): the Lagrangian embeddings of the literal supports
and the closedness of both labels are derived. This discharges the hypothesis `hBubble` of
`exists_retained_chain_two_pi_literal` and `profileBubbleMass_literal`. -/
theorem cylindricalLocalBubble_literal (A : StripData (nativeForm D))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    (K : Set (Xₘ D)) :
    CylindricalLocalBubble D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K :=
  cylindricalLocalBubble_of_datum D (cobordismFixedBoundaryLowerEmbedding hprofile P)
    (cobordismFixedBoundaryUpperEmbedding hR Q) (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
    (cobordismFixedBoundaryUpperEmbedding_range hR Q) A hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed₀)
    (isClosed_cobordismFixedBoundaryUpper_literal D hR Q hClosed₁) K

/-- **The retained chain on the literal cylindrical product.** For the literal labels
`cobordismFixedBoundaryLower profile (range P)` and `cobordismFixedBoundaryUpper hR (range Q)`, from the hypotheses of
the accepted selection theorem `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc` (zero
Hamiltonian, closed `range P` and `range Q`, Lagrangian factor maps, finitely many chords, transverse at their points,
in the form of that theorem): the Lagrangian embeddings of the literal supports and the closedness of both labels are
derived. This discharges the hypothesis `hChain` of `exists_retained_chain_two_pi_literal` and
`profileBubbleMass_literal`. -/
theorem cylindricalChainExtraction_literal (A : StripData (nativeForm D))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
        (cobordismFixedBoundaryUpper hR (range Q)))
      (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = g.val chordStart →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = g.val chordStart →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range)
    (K : Set (Xₘ D)) :
    CylindricalChainExtraction D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K :=
  cylindricalChainExtraction_of_datum D (cobordismFixedBoundaryLowerEmbedding hprofile P)
    (cobordismFixedBoundaryUpperEmbedding hR Q) (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
    (cobordismFixedBoundaryUpperEmbedding_range hR Q) A hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed₀)
    (isClosed_cobordismFixedBoundaryUpper_literal D hR Q hClosed₁) hFinite hTrans K

end Literal

end JainFirst.Unconditional.CrossBlock.Confined
