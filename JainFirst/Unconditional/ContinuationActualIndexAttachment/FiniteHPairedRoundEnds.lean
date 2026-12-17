module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalFrame
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShear

/-! Match the two genuinely copied ordered ends in the round coordinates
of the original certified product frames. This is the internal reference
pair, not a replacement of either continuation strip or its coefficients. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 _root_.JainFirst.Pairwise GraphTrace NativeInterface.V2
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
open Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Compare the *same* two original signed planes via the physical
frame change. Its compact round coordinates give one unitary at each
end, mapping both brane labels and commuting with the literal splice
after reading back in the real fibre. -/
theorem exists_finiteH_roundCopiedEndMatch
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T₀ T₁ : ℝ)
    (hω : (ωE).IsNondegenerate) (u v : C(Square,Target))
    (hCopies : ∀ d t, u (face d,t) = v (face d,t))
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    (F : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T₀ u))
    (G : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T₁ v))
    (eR fR : Fibre ≃L[ℝ] Raw)
    (hFR : mixedStageCobordismRelativeRoundReadout D F eR)
    (hGR : mixedStageCobordismRelativeRoundReadout D G fR)
    (Q₀ Q₁ : Bool → Bool → Submodule ℝ Fibre) :
    let u' := finiteHTaperedCenter W forward T₀ u
    let v' := finiteHTaperedCenter W forward T₁ v
    let q (d : Bool) : Square := (face d,chordStart)
    let B (d b : Bool) : BraneData Model Target := if b = true then
      (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        (planarGaugeDiffeomorph W (((1-(chordFinish : ℝ))*compactClock forward T₀ (face d))))
      else (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        (planarGaugeDiffeomorph W (((1-(chordStart : ℝ))*compactClock forward T₀ (face d))))
    let C (d : Bool) := mixedStageCobordismRelativeRealComparison D F G (q d) (q d)
    let σ₀ := hω.symplecticFormAt (u' (mid,mid))
    let σ₁ := hω.symplecticFormAt (v' (mid,mid))
    let J₀ := mixedStageCobordismRelativeCommonRound D F
    let J₁ := mixedStageCobordismRelativeCommonRound D G
    (∀ p x y, (ωE).eval₂ (u' p) (F.frame p x) (F.frame p y) = (ωE).eval₂ (u' (mid,mid)) x y) →
    (∀ p x y, (ωE).eval₂ (v' p) (G.frame p x) (G.frame p y) = (ωE).eval₂ (v' (mid,mid)) x y) →
    (∀ d a w, (F.frame (q d) (continuationIndexFibreShear a w) : Fibre) =
      continuationIndexFibreShear a (F.frame (q d) w)) →
    (∀ d a w, (G.frame (q d) (continuationIndexFibreShear a w) : Fibre) =
      continuationIndexFibreShear a (G.frame (q d) w)) →
    (∀ d b w, w ∈ Q₀ d b ↔ (B d b).TangentAt (u (q d))
      (finiteHPhysicalVerticalFrame W forward T₀ u F (q d) w)) →
    (∀ d b w, w ∈ Q₁ d b ↔ (B d b).TangentAt (v (q d))
      (finiteHPhysicalVerticalFrame W forward T₁ v G (q d) w)) →
    σ₀.Compatible J₀ ∧ σ₁.Compatible J₁ ∧
    ∃ (n : ℕ) (e f : Fibre ≃L[ℝ] H (n+1)) (a b : H (n+1) ≃L[ℂ] Raw)
      (Ω : SymplecticForm (H (n+1))) (U : Bool → Matrix.unitaryGroup (Fin (n+1)) ℂ),
      eR = e.trans (mixedStageCobordismRelativeEndpointRealReadout D a) ∧
      fR = f.trans (mixedStageCobordismRelativeEndpointRealReadout D b) ∧
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧
      Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n+1))) ∧
      (∀ x, e (J₀ x) = Complex.I • e x) ∧ (∀ x, f (J₁ x) = Complex.I • f x) ∧
      (∀ x y, Ω (e x) (e y) = σ₀ x y) ∧ (∀ x y, Ω (f x) (f y) = σ₁ x y) ∧
      (∀ d a w, C d (continuationIndexFibreShear a w) = continuationIndexFibreShear a (C d w)) ∧
      (∀ d w, Matrix.UnitaryGroup.toLinearIsometryEquiv (U d) (e w) = f (C d w)) ∧
      ∀ d b, ((Q₀ d b).map e.toLinearMap).map
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv (U d)).toLinearEquiv.restrictScalars ℝ).toLinearMap =
          (Q₁ d b).map f.toLinearMap := by
  intro u' v' q B C σ₀ σ₁ J₀ J₁ hAreaF hAreaG hShearF hShearG hNormF hNormG
  have hV (d : Bool) : u' (q d) = v' (q d) :=
    finiteHTaperedCenter_sameEnds W forward T₀ T₁ u v hCopies d chordStart
  have hC (d : Bool) (w : Fibre) : (G.frame (q d) (C d w) : Fibre) = F.frame (q d) w :=
    mixedStageCobordismRelativeRealComparison_apply D F G (q d) (q d) w
  have hComm (d : Bool) (a : ℝ) (w : Fibre) :
      C d (continuationIndexFibreShear a w) = continuationIndexFibreShear a (C d w) := by
    apply (G.frame (q d)).injective
    calc
      _ = F.frame (q d) (continuationIndexFibreShear a w) := hC d _
      _ = continuationIndexFibreShear a (F.frame (q d) w) := hShearF d a w
      _ = continuationIndexFibreShear a (G.frame (q d) (C d w)) :=
        congrArg (continuationIndexFibreShear a) (hC d w).symm
      _ = _ := (hShearG d a (C d w)).symm
  have hE (d : Bool) (w : Fibre) :
      (finiteHPhysicalVerticalFrame W forward T₁ v G (q d) (C d w) : Fibre) =
        finiteHPhysicalVerticalFrame W forward T₀ u F (q d) w := by
    have hTime : (1-((q d).2 : ℝ))*compactClock forward T₁ (q d).1 =
        (1-((q d).2 : ℝ))*compactClock forward T₀ (q d).1 := by
      cases d <;> simp only [q, Bool.false_eq_true, ite_false, ite_true,
        compactClock_chordStart,compactClock_chordFinish]
    let M (p : Target) (x : Fibre) : Fibre :=
      mfderiv Model Model (planarGaugeMotion W (((1-((q d).2 : ℝ))*compactClock forward T₀ (q d).1))) p x
    calc
      _ = M (v' (q d)) (G.frame (q d) (C d w)) :=
        by
          rw [finiteHPhysicalVerticalFrame_apply,hTime]
      _ = M (u' (q d)) (F.frame (q d) w) := congrArg₂ M (hV d).symm (hC d w)
      _ = _ := (finiteHPhysicalVerticalFrame_apply W forward T₀ u F (q d) w).symm
  have hQ (d b : Bool) (w : Fibre) : w ∈ Q₀ d b ↔ C d w ∈ Q₁ d b := by
    have he : u (q d) = v (q d) := hCopies d chordStart
    let T (p : Target) (x : Fibre) : Prop := (B d b).TangentAt p x
    exact (hNormF d b w).trans ((congrArg₂ T he (hE d w).symm).to_iff.trans
      (hNormG d b (C d w)).symm)
  have hσ₀ : mixedStageCobordismRelativeCommonForm D F = σ₀ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change mixedStageCobordismRelativeCommonForm D F x y = hω.symplecticFormAt (u' (mid,mid)) x y
    rw [mixedStageCobordismRelativeCommonForm_eval D F hAreaF (mid,mid),hAreaF,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have hσ₁ : mixedStageCobordismRelativeCommonForm D G = σ₁ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change mixedStageCobordismRelativeCommonForm D G x y = hω.symplecticFormAt (v' (mid,mid)) x y
    rw [mixedStageCobordismRelativeCommonForm_eval D G hAreaG (mid,mid),hAreaG,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have hc₀ : σ₀.Compatible J₀ := by
    rw [← hσ₀]
    exact mixedStageCobordismRelativeCommonForm_roundCompatible D F
  have hc₁ : σ₁.Compatible J₁ := by
    rw [← hσ₁]
    exact mixedStageCobordismRelativeCommonForm_roundCompatible D G
  obtain ⟨n,e,f,a,b,Ω,_hn,he,hf,hFR',hGR',hΩ,hΩJ,heJ,hfJ,heΩ,hfΩ⟩ :=
    exists_mixedStageCobordismRelativePairedEuclideanNormalForm D F G eR fR hFR hGR hAreaF hAreaG
  choose U hU using fun d ↦ exists_mixedStageCobordismRelativeUnitaryComparison D F G (q d) (q d)
    e f a b hFR' hGR' (hV d) (ωE) (heΩ (q d)) (hfΩ (q d))
  have heσ (x y : Fibre) : Ω (e x) (e y) = σ₀ x y := by
    change Ω (e x) (e y) = hω.symplecticFormAt (u' (mid,mid)) x y
    rw [← hΩ,heΩ (mid,mid),hAreaF,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have hfσ (x y : Fibre) : Ω (f x) (f y) = σ₁ x y := by
    change Ω (f x) (f y) = hω.symplecticFormAt (v' (mid,mid)) x y
    rw [← hΩ,hfΩ (mid,mid),hAreaG,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  refine ⟨hc₀,hc₁,n,e,f,a,b,Ω,U,he,hf,hΩ,hΩJ,heJ,hfJ,heσ,hfσ,hComm,hU,?_⟩
  intro d b
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨C d w,(hQ d b w).1 hw,(hU d w).symm⟩
  · rintro ⟨w,hw,rfl⟩
    let x := (C d).symm w
    have hx : C d x = w := (C d).apply_symm_apply w
    have hxQ : x ∈ Q₀ d b := (hQ d b x).2 (hx.symm ▸ hw)
    exact ⟨e x,⟨x,hxQ,rfl⟩,(hU d x).trans (congrArg f hx)⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_roundCopiedEndMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_roundCopiedEndMatch

end JainFirst.Unconditional.ContinuationActualIndexAttachment
