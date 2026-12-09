module

public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsAnalyticFrame
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsRestoreTrace
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState

/-! The actual pair of held moving states has a restored analytic
index loop in the very paired measured coordinates of its copied ends.
Identification of this loop with the native collared class is separate. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" => EuclideanSpace ℂ (Fin (n+1))
local notation "RealH" => realSubspace (Fin (n+1))
local notation "edge" b:max => ite (b = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct

/-- The copied-end comparison supplies the single ordered unitary and
the same shear change at both ends. The exact fixed-`e` models and
their original weighted indices produce a based loop restoring both
raw traces, including after the original complex coordinate readout. -/
theorem exists_retainedMovingK_orderedMeasuredRelativeLoop
    (δ : ℝ) (P : Bool → Bool → ℝ → Submodule ℝ Fibre)
    (L : (i : Bool) → StripW1p δ (P i) 4 →L[ℝ] StripLp (E := Fibre) 4)
    (Q : Bool → Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ)
    (hω : (ωE).IsNondegenerate) (p : Bool → Target)
    (e : Bool → Fibre ≃L[ℝ] H) (a : Bool → H ≃L[ℂ] Raw) (eRaw : Bool → Fibre ≃L[ℝ] Raw)
    (hReadout : ∀ i, eRaw i = (e i).trans (mixedStageCobordismRelativeEndpointRealReadout D (a i)))
    (Ω : SymplecticForm H) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hΩJ : Ω.Compatible (AlmostComplexStructure.ofComplexModule H))
    (hArea : ∀ i x y, Ω (e i x) (e i y) = hω.symplecticFormAt (p i) x y)
    (U : Bool → Matrix.unitaryGroup (Fin (n+1)) ℂ) (C : Bool → Fibre ≃L[ℝ] Fibre)
    (hC : ∀ d g x, C d (continuationIndexFibreShear g x) = continuationIndexFibreShear g (C d x))
    (hU : ∀ d x, Matrix.UnitaryGroup.toLinearIsometryEquiv (U d) (e false x) = e true (C d x)) :
    let P' (i : Bool) := continuationIndexNormalizedPlanes (P i) (gain false) (gain true)
    let Q' (i : Bool) := continuationIndexNormalizedEndPlanes (Q i) gain
    let N (i b : Bool) (s : ℝ) := (P' i b s).map (e i).toLinearMap
    let Qm (i d b : Bool) := (Q' i d b).map (e i).toLinearMap
    (∀ d b, (Qm false d b).map
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv (U d)).toLinearEquiv.restrictScalars ℝ).toLinearMap =
        Qm true d b) →
    (∀ i, (∀ d b, Ω.IsLagrangian (Qm i d b)) ∧
      (∀ d, Disjoint (Qm i d false) (Qm i d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 (N i) (Qm i)) ∧
      (L i).IsFredholm ∧
      (L i).index = (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 (N i) 4).index) →
    ∃ (B : Bool → Bool → ChordInterval → H ≃L[ℂ] H) (Θ : Path (1 : Circle) 1),
      (∀ i b s, (RealH).map ((B i b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P i b s).map (e i).toLinearMap) ∧
      (∀ i b s, ((RealH).map ((B i b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((a i).toLinearMap.restrictScalars ℝ) = (P i b s).map (eRaw i).toLinearMap) ∧
      (∀ t, Θ t = relativeComplexFramePhase (B false) (B true) t) ∧
      (L false).IsFredholm ∧ (L true).IsFredholm ∧
      (L false).index - (L true).index = Circle.degree Θ := by
  intro P' Q' N Qm hEndQ hState
  obtain ⟨hQL₀,_hDisj₀,⟨T₀⟩,hF₀,hI₀⟩ := hState false
  obtain ⟨hQL₁,hDisj₁,⟨T₁⟩,hF₁,hI₁⟩ := hState true
  obtain ⟨A₀,A₁,Γ,hA₀,hA₁,hB₀,hB₁,hLag₀,hLag₁,hEnd,hΓ,hInd⟩ :=
    exists_selectedOrderedEnds_analyticFrameLoop Ω Ω hΩJ hΩJ hΩ hΩ T₀ T₁
      hQL₀ hQL₁ hDisj₁ U hEndQ
  have hA (i : Bool) (x y : Fibre) : Ω (e i x) (e i y) = (ωE).eval₂ (p i) x y :=
    (hArea i x y).trans (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω (p i) x y)
  have hRestore (i b : Bool) (s : ℝ) :
      (P' i b s).map (continuationIndexSplicedShear (gain false) (gain true) (s,(edge b : ℝ))).toLinearMap =
        P i b s := by
    have hEdge : (edge b : ℝ) = (if b = true then 1 else 0) := by
      cases b
      · rfl
      · rfl
    rw [hEdge]
    apply Submodule.map_comap_eq_self
    intro w _
    refine ⟨continuationIndexSplicedShear (D := D) (-(gain false)) (-(gain true))
      (s,if b = true then 1 else 0) w, ?_⟩
    have hi := continuationIndexSplicedShear_inverse (D := D)
      (-(gain false)) (-(gain true)) (s, if b = true then 1 else 0) w
    simpa only [ContinuousLinearMap.coe_coe, neg_neg] using hi
  obtain ⟨B₀,B₁,Θ,hRaw₀,hRaw₁,hΘ,hDeg⟩ :=
    exists_selectedOrderedEnds_restoredTraceLoop (P false) (P true) (P' false) (P' true)
      (e false) (e true) (p false) (p true) Ω Ω hΩJ hΩJ (hA false) (hA true)
      (gain false) (gain true) (hRestore false) (hRestore true) A₀ A₁ hA₀ hA₁ hB₀ hB₁ hLag₀ hLag₁
      U C hC hU hEnd Γ hΓ
  let B (i : Bool) : Bool → ChordInterval → H ≃L[ℂ] H := if i then B₁ else B₀
  have hRaw (i b : Bool) (s : ℝ) :
      (RealH).map ((B i b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P i b s).map (e i).toLinearMap := by
    cases i
    · exact hRaw₀ b s
    · exact hRaw₁ b s
  have hNativePlane (i b : Bool) (s : ℝ) :
      ((RealH).map ((B i b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((a i).toLinearMap.restrictScalars ℝ) = (P i b s).map (eRaw i).toLinearMap := by
    calc
      _ = ((P i b s).map (e i).toLinearMap).map ((a i).toLinearMap.restrictScalars ℝ) :=
        congrArg (fun S : Submodule ℝ H ↦ S.map ((a i).toLinearMap.restrictScalars ℝ)) (hRaw i b s)
      _ = (P i b s).map ((e i).trans (mixedStageCobordismRelativeEndpointRealReadout D (a i))).toLinearMap :=
        (Submodule.map_comp (e i).toLinearMap ((a i).toLinearMap.restrictScalars ℝ) (P i b s)).symm
      _ = _ := congrArg (fun m : Fibre ≃L[ℝ] Raw ↦ (P i b s).map m.toLinearMap) (hReadout i).symm
  refine ⟨B,Θ,hRaw,hNativePlane,hΘ,hF₀,hF₁,?_⟩
  exact (congrArg₂ (fun a b : ℤ ↦ a-b) hI₀ hI₁).trans (hInd.trans hDeg)

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedMovingK_orderedMeasuredRelativeLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedMovingK_orderedMeasuredRelativeLoop

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
