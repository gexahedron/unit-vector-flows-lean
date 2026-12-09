module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHNormalizedAnalyticPacket
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRoundReadback
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPairedRoundEnds
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKFixedMeasuredRoundIndex
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKOrderedMeasuredRelativeLoop

/-!
# Derive the relative loop of the original two weighted state operators

The two normalized packets are the output of the original-state reduction,
not an assumed relative-index formula. The same physical frames and complete
copied ends determine the common measured coordinates and their unitary end
comparison. The resulting loop spans the original raw trace planes and its
degree is proved to be the difference of the original weighted indices.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 _root_.JainFirst.Pairwise GraphTrace NativeInterface.V2 Native.StripAnalysis
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct

-- Use the existing restricted normed-space structure directly, as in the
-- maintained moving-section implementation; do not unfold the weighted
-- state subtype during each local instance search.
private local instance finiteHLoopStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Compute the relative analytic loop from the two original state packets
and the literal end-plane readbacks. In particular neither an analytic loop
nor an equality of index differences with its degree is a premise. -/
theorem finiteH_originalAnalyticLoop_of_normalizedStates
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : Bool → ℝ)
    (hω : (ωE).IsNondegenerate) (u : Bool → C(Square,Target))
    (hCopies : ∀ d t, u false (face d,t) = u true (face d,t))
    (hStat : ∀ i d t, u i (face d,t) = u i (face d,chordStart))
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    (F : ∀ i, CobordismFixedBoundaryAmbientFrame incl
      (finiteHTaperedCenter W forward (T i) (u i)))
    (hRotation : ∀ i, MovingFrameRotationData
      (finiteHTaperedCenter W forward (T i) (u i)) (F i))
    (δ : ℝ) (P : Bool → Bool → ℝ → Submodule ℝ Fibre)
    (L : ∀ i, StripW1p δ (P i) 4 →L[ℝ] StripLp (E := Fibre) 4)
    (Q : Bool → Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ)
    (Jmid : Bool → AlmostComplexStructure Fibre)
    (a : ∀ i, FiniteHNormalizedAnalyticPacket δ (P i) (Q i) gain
      (hω.symplecticFormAt ((finiteHTaperedCenter W forward (T i) (u i)) (mid,mid)))
      (Jmid i) (L i)) :
    let B (d b : Bool) : BraneData Model Target := if b = true then
      (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        (planarGaugeDiffeomorph W (((1-(chordFinish : ℝ))*compactClock forward (T false) (face d))))
      else (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        (planarGaugeDiffeomorph W (((1-(chordStart : ℝ))*compactClock forward (T false) (face d))))
    (∀ i d b w, w ∈ continuationIndexNormalizedEndPlanes (Q i) gain d b ↔
      (B d b).TangentAt (u i (face d,chordStart))
        (finiteHPhysicalVerticalFrame W forward (T i) (u i) (F i) (face d,chordStart) w)) →
    ∃ (n : ℕ) (e : Bool → Fibre ≃L[ℝ] H (n+1)) (c : Bool → H (n+1) ≃L[ℂ] Raw)
      (r : Bool → Fibre ≃L[ℝ] Raw),
      (∀ i, r i = (e i).trans (mixedStageCobordismRelativeEndpointRealReadout D (c i))) ∧
      ∃ (hRound : ∀ i, mixedStageCobordismRelativeRoundReadout D (F i) (r i)),
        (∀ i d t, mixedStageCobordismRelativeComplexFrame D (F i) (r i) (hRound i) (face d,t) =
          mixedStageCobordismRelativeComplexFrame D (F i) (r i) (hRound i) (face d,mid)) ∧
        ∃ (A : Bool → Bool → ChordInterval → H (n+1) ≃L[ℂ] H (n+1))
          (Θ : Path (1 : Circle) 1),
          (∀ i b s, (realSubspace (Fin (n+1))).map
            ((A i b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
              (P i b s).map (e i).toLinearMap) ∧
          (∀ t, Θ t = relativeComplexFramePhase (A false) (A true) t) ∧
          (L false).IsFredholm ∧ (L true).IsFredholm ∧
          (L false).index - (L true).index = Circle.degree Θ := by
  intro B hEndTrace
  choose r hRound hArea hShear hEnd using
    fun i ↦ exists_finiteH_roundFrameReadback W forward (T i) (u i) (F i)
      (hRotation i) (hStat i)
  let v (i : Bool) : C(Square,Target) := finiteHTaperedCenter W forward (T i) (u i)
  let σ (i : Bool) : SymplecticForm Fibre := hω.symplecticFormAt (v i (mid,mid))
  let Jround (i : Bool) : AlmostComplexStructure Fibre :=
    mixedStageCobordismRelativeCommonRound D (F i)
  let Qn (i : Bool) : Bool → Bool → Submodule ℝ Fibre :=
    continuationIndexNormalizedEndPlanes (Q i) gain
  let C (d : Bool) : Fibre ≃L[ℝ] Fibre :=
    mixedStageCobordismRelativeRealComparison D (F false) (F true)
    (face d,chordStart) (face d,chordStart)
  obtain ⟨hRound₀,hRound₁,n,e₀,e₁,c₀,c₁,Ω,U,hr₀,hr₁,hΩ,hΩJ,
      heI₀,heI₁,heArea₀,heArea₁,hComm,hU,hEndQ⟩ :=
    exists_finiteH_roundCopiedEndMatch W forward (T false) (T true) hω (u false) (u true) hCopies j₀ j₁
      (F false) (F true) (r false) (r true) (hRound false) (hRound true) (Qn false) (Qn true)
      (hArea false) (hArea true) (hShear false) (hShear true) (hEndTrace false) (hEndTrace true)
  let e (i : Bool) : Fibre ≃L[ℝ] H (n+1) := if i then e₁ else e₀
  let c (i : Bool) : H (n+1) ≃L[ℂ] Raw := if i then c₁ else c₀
  have hRead (i : Bool) : r i = (e i).trans (mixedStageCobordismRelativeEndpointRealReadout D (c i)) := by
    cases i
    · exact hr₀
    · exact hr₁
  have hRoundCompatible (i : Bool) : (σ i).Compatible (Jround i) := by
    cases i
    · exact hRound₀
    · exact hRound₁
  have heArea (i : Bool) (x y : Fibre) : Ω (e i x) (e i y) = σ i x y := by
    cases i
    · exact heArea₀ x y
    · exact heArea₁ x y
  have heI (i : Bool) (x : Fibre) : e i (Jround i x) = Complex.I • e i x := by
    cases i
    · exact heI₀ x
    · exact heI₁ x
  let Pn (i : Bool) : Bool → ℝ → Submodule ℝ Fibre :=
    continuationIndexNormalizedPlanes (P i) (gain false) (gain true)
  let N (i b : Bool) (s : ℝ) : Submodule ℝ (H (n+1)) :=
    (Pn i b s).map (e i).toLinearMap
  let Qm (i d b : Bool) : Submodule ℝ (H (n+1)) :=
    (Qn i d b).map (e i).toLinearMap
  have hReduction (i : Bool) : (L i).IsFredholm ∧
      (Native.Slice.Block.stripConstantPrincipal
        (Jmid i).toLinearMap.toContinuousLinearMap 0 (Pn i) 4).IsFredholm ∧
      (L i).index = (Native.Slice.Block.stripConstantPrincipal
        (Jmid i).toLinearMap.toContinuousLinearMap 0 (Pn i) 4).index :=
    ⟨(a i).fredholm,(a i).modelFredholm,(a i).index_eq⟩
  have hState : ∀ i, (∀ d b, Ω.IsLagrangian (Qm i d b)) ∧
      (∀ d, Disjoint (Qm i d false) (Qm i d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 (N i) (Qm i)) ∧
      (L i).IsFredholm ∧
      (L i).index = (Native.Slice.Block.stripConstantPrincipal
        (stripEuclideanPrincipal (n+1)) 0 (N i) 4).index :=
    retainedMovingK_pairedFixedMeasuredRound_index (D := D) (n := n) δ P L Q gain σ Jmid Jround
      (fun i ↦ (a i).compatible) hRoundCompatible e Ω heArea heI
      (fun i ↦ (a i).r) (fun i ↦ (a i).r_pos)
      (fun i ↦ (a i).Y) (fun i ↦ (a i).YE)
      (fun i ↦ (a i).Y_idem) (fun i ↦ (a i).YE_idem)
      (fun i ↦ (a i).Y_smooth) (fun i ↦ (a i).Y_rate)
      (fun i ↦ (a i).lag) (fun i ↦ (a i).endLag) (fun i ↦ (a i).endDisjoint)
      (fun i ↦ (a i).Y_range) (fun i ↦ (a i).YE_range) hReduction
  obtain ⟨A,Θ,hA,_hARaw,hΘ,hFred₀,hFred₁,hIndex⟩ :=
    exists_retainedMovingK_orderedMeasuredRelativeLoop (D := D) (n := n)
      δ P L Q gain hω (fun i ↦ v i (mid,mid))
      e c r hRead Ω hΩ hΩJ heArea U C hComm hU hEndQ hState
  exact ⟨n,e,c,r,hRead,hRound,hEnd,A,Θ,hA,hΘ,hFred₀,hFred₁,hIndex⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalAnalyticLoop_of_normalizedStates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_originalAnalyticLoop_of_normalizedStates

end JainFirst.Unconditional.ContinuationActualIndexAttachment
