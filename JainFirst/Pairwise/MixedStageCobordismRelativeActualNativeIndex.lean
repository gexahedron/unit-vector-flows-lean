module

public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage
public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum

/-!
# The actual fixed zero-H relative index and the two physical disc classes

The original compatible time-dependent derivative, the constant native
round reference operator, and the measured Euclidean reference all use
the identical true curved trace in its original physical frame. The
relative signed integer is the determinant Maslov of the original closed
labelled difference, hence exactly the sum of its two ordinary classes.
-/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance mixedStageCobordismRelativeActualNativeExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))


variable (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P)) (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)), C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)), C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}
  {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)}
  (u v : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
  (G : CobordismFixedBoundaryAmbientFrame (actualInclusion D) v.map)

variable
  (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
  (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
  (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
  (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁)

/-- The selected pair uses one positive interval, the literal weighted
traces, and the actual derivatives of the original sections. -/
@[expose] def MixedStageCobordismRelativeActualIndexConclusion : Prop := by
  exact ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
    ∃ (U : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) F hU₀ hU₁ δ A)
      (V : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) G hV₀ hV₁ δ A),
      MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v (U.index - V.index)

include hj₀ hj₁ hC₀ hC₁

/-- The actual weighted fixed zero-H sections for two same-ended strips
have the full native signed index difference. The ordinary lower and upper
relative classes are the literal summands of the original polygon
classes, not a surrogate winding or an assumed integer normalization. -/
theorem exists_mixedStageCobordismRelativeActualNativeIndex_eq_disc
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hσ : (nativeForm D).IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    MixedStageCobordismRelativeActualIndexConclusion D j₀ j₁ hR profile P rest C u v F G hU₀ hU₁ hV₀ hV₁ := by
  unfold MixedStageCobordismRelativeActualIndexConclusion
  have hFace (w : Strip A input output) (d : Bool) (t : ChordInterval) :
      w.map (side d,t) = w.map (side d,mid) := by
    cases d
    · have h₀ := (w.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
      have h₁ := (w.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
      exact h₀.trans h₁.symm
    · have h₀ := (w.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
      have h₁ := (w.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
      exact h₀.trans h₁.symm
  have hMeet (d : Bool) : u.map (side d,mid) = v.map (side d,mid) := by
    cases d
    · exact (u.atOutput mid).trans (v.atOutput mid).symm
    · exact (u.atInput mid).trans (v.atInput mid).symm
  have hq₀ (d : Bool) := (hp₀ d).trans (hMeet d)
  have hq₁ (d : Bool) := (hp₁ d).trans (hMeet d)
  obtain ⟨εM,hεM,hMeasured⟩ := exists_mixedStageCobordismRelativeNativeRoundIndex_eq_disc
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ u v F G PF PG
    hZero hσ hL₀ hL₁ p₀ p₁ hp₀ hp₁ hTrans hU₀ hU₁ hV₀ hV₁
  obtain ⟨T,_,ε₀,hε₀,hRef₀⟩ := exists_mixedStageCobordismRelativeNativeRoundSection D j₀ j₁ u hZero F
    hσ PF.area hL₀ hL₁ hU₀ hU₁ PF.rate_pos (hFace u) PF.readout PF.matrix p₀ p₁ hp₀ hp₁ hTrans
  obtain ⟨S,_,ε₁,hε₁,hRef₁⟩ := exists_mixedStageCobordismRelativeNativeRoundSection D j₀ j₁ v hZero G
    hσ PG.area hL₀ hL₁ hV₀ hV₁ PG.rate_pos (hFace v) PG.readout PG.matrix p₀ p₁ hq₀ hq₁ hTrans
  refine ⟨min εM (min ε₀ ε₁), lt_min hεM (lt_min hε₀ hε₁), fun δ hδ hδε ↦ ?_⟩
  have hδεM := hδε.trans_le (min_le_left εM (min ε₀ ε₁))
  have hδε' := hδε.trans_le (min_le_right εM (min ε₀ ε₁))
  obtain ⟨C₀,_,hMap₀,hFD₀,hFred₀,hRound₀,hIndex₀⟩ := hRef₀ δ hδ (hδε'.trans_le (min_le_left _ _))
  obtain ⟨C₁,_,hMap₁,hFD₁,hFred₁,hRound₁,hIndex₁⟩ := hRef₁ δ hδ (hδε'.trans_le (min_le_right _ _))
  let U : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) F hU₀ hU₁ δ A :=
    ⟨T,C₀,hMap₀,hFD₀,hFred₀⟩
  let V : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) G hV₀ hV₁ δ A :=
    ⟨S,C₁,hMap₁,hFD₁,hFred₁⟩
  refine ⟨U,V,?_⟩
  have h := hMeasured δ hδ hδεM hRound₀ hRound₁
  exact (congrArg₂ (fun x y : ℤ ↦ x - y) hIndex₀ hIndex₁).symm ▸ h

end JainFirst.Pairwise
