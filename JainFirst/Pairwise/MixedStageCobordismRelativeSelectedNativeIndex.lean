module

public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
public import JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice

/-!
# The physical signed index and slice on the selected cylindrical pair

The literal lower planar graph and compact brane and the cylindrical
upper trace with its remaining factors supply both Lagrangian maps and
the determinant sections. The two genuine transverse endpoint points
suffice; no end frames, rates, loop, index or chart are supplied.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "Rest" D:max => (D → UnitSphere)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "PairModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₘ" D:max => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) PairModel) (sphereProductModel D))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PairModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (Rest D)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (Rest D))

local instance mixedStageCobordismRelativeSelectedTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance mixedStageCobordismRelativeSelectedTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {A : StripData (nativeForm D)}
  {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
    (cobordismFixedBoundaryUpper hR (range Q))}

/-- The selected original two strips have actual section zeros, full
Fredholm index difference and the two physical ordinary disc
contributions. Each nonstationary input has the normalized physical
linear slice in that exact section. -/
theorem exists_mixedStageCobordismRelativeSelectedNativeIndex_withPhysicalSlices
    (u v : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (P : N₀ → (Pair × (Rest D))))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (Q : N₁ → (Rest D)))
    (hTrans : ∀ (b : Bool) (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = u.map (side b,mid) →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = u.map (side b,mid) →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range) :
    let j₀ := cobordismFixedBoundaryLowerEmbedding hprofile P
    let j₁ := cobordismFixedBoundaryUpperEmbedding hR Q
    ∃ (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))))
      (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
      (G : CobordismFixedBoundaryAmbientFrame (actualInclusion D) v.map),
    ∃ (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
      (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
      (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
      (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁),
    MixedStageCobordismRelativeActualIndexSliceConclusion D j₀ j₁ hR profile (range P) (range Q) C u v F G
      hU₀ hU₁ hV₀ hV₁ := by
  intro j₀ j₁
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b,t) = u.map (side b,mid) := by
    cases b
    · have h₀ := (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
      have h₁ := (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
      exact h₀.trans h₁.symm
    · have h₀ := (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
      have h₁ := (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
      exact h₀.trans h₁.symm
  have hj₀ : range j₀ = cobordismFixedBoundaryLower profile (range P) :=
    cobordismFixedBoundaryLowerEmbedding_range hprofile P
  have hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q) :=
    cobordismFixedBoundaryUpperEmbedding_range hR Q
  have hp₀ (b : Bool) : ∃ p : ℝ × N₀, j₀ p = u.map (side b,mid) := by
    obtain ⟨p,hp⟩ : u.map (side b,chordStart) ∈ range j₀ := hj₀.symm ▸ (u.atLower (side b))
    exact ⟨p,hp.trans (hFace b chordStart)⟩
  have hp₁ (b : Bool) : ∃ p : cylindricalTrace hR × N₁, j₁ p = u.map (side b,mid) := by
    obtain ⟨p,hp⟩ : u.map (side b,chordFinish) ∈ range j₁ := hj₁.symm ▸ (u.atUpper (side b))
    exact ⟨p,hp.trans (hFace b chordFinish)⟩
  choose a₀ ha₀ using hp₀
  choose a₁ ha₁ using hp₁
  obtain ⟨C,hC₀,hC₁⟩ := exists_mixedStageCobordismRelativeNativeSections D hR hprofile P Q hClosed₀ hClosed₁ hLag₀ hLag₁
  refine ⟨C,?_⟩
  exact exists_mixedStageCobordismRelativeTransverseNativeIndex_withPhysicalSlices
    D j₀ j₁ hR profile (range P) (range Q) hj₀ hj₁ C hC₀ hC₁ u v hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    a₀ a₁ ha₀ ha₁ (fun b ↦ hTrans b _ _ (ha₀ b) (ha₁ b))

end JainFirst.Pairwise
