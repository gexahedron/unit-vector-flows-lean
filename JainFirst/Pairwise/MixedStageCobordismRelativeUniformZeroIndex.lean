module

public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# Signed readout on the preselected zero-weight sections

The comparison is applied to the literal zero-weight sections already
selected by a weighted family. It does not choose replacement tubes or
frames and evaluates the known variable-principal comparison at zero.
-/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis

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
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance mixedStageCobordismRelativeUniformZeroExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))


/-- The selected original zero-weight section has the same index as its
exact native round principal. No new tube or section is chosen. -/
theorem mixedStageCobordismRelativeActualZeroWeightIndex_eq_round
    {A : StripData (nativeForm D)} {L₀ L₁ : Set (Xₘ D)} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (hσ : (nativeForm D).IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {T : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ u.map F.matrix}
    (C₀ : CobordismFixedBoundarySpatialSectionData A T 0
      (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame h₀ h₁))
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    C₀.linearization.IsFredholm ∧ (mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ F h₀ h₁ 0).IsFredholm ∧
      C₀.linearization.index = (mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ F h₀ h₁ 0).index := by
  have hFace (b : Bool) (t : ChordInterval) : u.map (side b,t) = u.map (side b,mid) := by
    cases b
    · have h₀' := (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
      have h₁' := (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
      exact h₀'.trans h₁'.symm
    · have h₀' := (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
      have h₁' := (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
      exact h₀'.trans h₁'.symm
  have hForm : hσ.symplecticFormAt (u.map (mid,mid)) = mixedStageCobordismRelativeCommonForm D F := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change hσ.symplecticFormAt (u.map (mid,mid)) a b = mixedStageCobordismRelativeCommonForm D F a b
    calc
      _ = (nativeForm D).eval₂ (u.map (mid,mid)) a b := SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hσ _ _ _
      _ = (nativeForm D).eval₂ (u.map (mid,mid)) (F.frame (mid,mid) a) (F.frame (mid,mid) b) :=
        (PF.area (mid,mid) a b).symm
      _ = _ := (mixedStageCobordismRelativeCommonForm_eval D F PF.area (mid,mid) a b).symm
  have hCompat : (hσ.symplecticFormAt (u.map (mid,mid))).Compatible (mixedStageCobordismRelativeCommonRound D F) := by
    rw [hForm]
    exact mixedStageCobordismRelativeCommonForm_roundCompatible D F
  obtain ⟨ε,hε,hCompare⟩ := exists_cobordismFixedBoundary_actualNative_index_eq_constant
    (E := Rₘ D) (A := A) (u := u.map) (F := F)
    h₀ h₁ C₀ hσ PF.area hL₀ hL₁ u.smooth PF.rate_pos hFace PF.readout PF.matrix p₀ p₁ hp₀ hp₁ hTrans
    (mixedStageCobordismRelativeCommonRound D F) hCompat
  rw [C₀.linearization_eq_centreSymbol]
  exact hCompare 0 (by simpa only [abs_zero] using hε)

section Pair

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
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

include hj₀ hj₁ hC₀ hC₁

/-- The literal original zero-weight derivatives chosen by a single
physical family have the signed native disc-class difference. The
sections, tubes and frames in the conclusion are exactly the inputs. -/
theorem mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc
    {T₀ : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ u.map F.matrix}
    {T₁ : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ v.map G.matrix}
    (U : CobordismFixedBoundarySpatialSectionData A T₀ 0
      (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame hU₀ hU₁))
    (V : CobordismFixedBoundarySpatialSectionData A T₁ 0
      (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ v.map G.frame hV₀ hV₁))
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hσ : (nativeForm D).IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v
      (U.linearization.index - V.linearization.index) := by
  have hMeet (d : Bool) : u.map (side d,mid) = v.map (side d,mid) := by
    cases d
    · exact (u.atOutput mid).trans (v.atOutput mid).symm
    · exact (u.atInput mid).trans (v.atInput mid).symm
  obtain ⟨_,hRound₀,hI₀⟩ := mixedStageCobordismRelativeActualZeroWeightIndex_eq_round D j₀ j₁ u hZero F PF
    hσ hL₀ hL₁ hU₀ hU₁ U p₀ p₁ hp₀ hp₁ hTrans
  obtain ⟨_,hRound₁,hI₁⟩ := mixedStageCobordismRelativeActualZeroWeightIndex_eq_round D j₀ j₁ v hZero G PG
    hσ hL₀ hL₁ hV₀ hV₁ V p₀ p₁ (fun b ↦ (hp₀ b).trans (hMeet b)) (fun b ↦ (hp₁ b).trans (hMeet b)) hTrans
  obtain ⟨ε,hε,hSigned⟩ := exists_mixedStageCobordismRelativeNativeRoundIndex_eq_disc
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ u v F G PF PG hZero hσ hL₀ hL₁ p₀ p₁ hp₀ hp₁ hTrans
    hU₀ hU₁ hV₀ hV₁
  exact (congrArg₂ (fun x y : ℤ ↦ x - y) hI₀ hI₁).symm ▸ hSigned 0 le_rfl hε hRound₀ hRound₁

end Pair

end JainFirst.Pairwise
