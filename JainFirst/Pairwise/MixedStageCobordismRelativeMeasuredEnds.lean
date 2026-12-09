module

public import JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
public import JainFirst.Native.BlockF2CompatibleStripInverse
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates

/-!
# The exact measured pair at each fixed zero-H end

The lower and upper limiting planes are the same original carrier tangent
ranges that appear in the time-dependent end analysis. The area identities
of the two normalizations give Lagrangian and transverse Euclidean models
and one comparison unitary for the pair. The constant round inverse gap
is a result rather than another hypothesis.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal exists_smallWeight_stripConstantPrincipal_isInvertible)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "End" d:max => (edge d, stripTransportMidpoint)

local instance mixedStageCobordismRelativeMeasuredEndsExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {u v : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v)
  {n : ℕ} (e f : (Rₘ D) ≃L[ℝ] H n)

/-- The selected common chord point has the literal two physical tangent
spaces. Read their images in the actual frame and the measured model. -/
def mixedStageCobordismRelativeEndpointPlanes
    (p₀ : Bool → N₀) (p₁ : Bool → N₁) (d b : Bool) : Submodule ℝ (H n) :=
  (ite (b = true)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range)).map
      ((F.frame (End d)).symm.trans e).toLinearMap

variable {form : SmoothTwoForm (Iₘ D) (Xₘ D)}

/-- Each measured tangent pair is actually Lagrangian and transverse. The
proof transports the same native end form, not a second choice of collar. -/
theorem mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint
    (hσ : form.IsNondegenerate) (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    {p₀ : Bool → N₀} {p₁ : Bool → N₁} (d : Bool)
    (hp₀ : j₀ (p₀ d) = u (End d)) (hp₁ : j₁ (p₁ d) = u (End d))
    (ht : Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range)
    (Ω : SymplecticForm (H n)) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hω : ∀ x y, (inner ℂ (e x) (e y)).im = form.eval₂ (u (End d)) (F.frame (End d) x) (F.frame (End d) y)) :
    let Q := mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F e p₀ p₁ d
    Ω.IsLagrangian (Q false) ∧ Ω.IsLagrangian (Q true) ∧ Disjoint (Q false) (Q true) := by
  obtain ⟨h₀,h₁,hT⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F d hL₀ hL₁ hp₀ hp₁ ht
  let σEnd := cobordismFixedBoundary_timeEndForm hσ F d
  let A := (F.frame (End d)).symm.toLinearEquiv
  have hMeas : σEnd.transport e.toLinearEquiv = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change σEnd.transport e.toLinearEquiv x y = Ω x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    calc
      _ = σEnd x y := SymplecticForm.transport_apply_apply _ _ _ _
      _ = hσ.symplecticFormAt (u (End d)) (F.frame (End d) x) (F.frame (End d) y) :=
        SymplecticForm.transport_apply _ A _ _
      _ = form.eval₂ (u (End d)) (F.frame (End d) x) (F.frame (End d) y) :=
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hσ _ _ _
      _ = (inner ℂ (e x) (e y)).im := (hω x y).symm
      _ = _ := hΩ _ _
  let L₀ := (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range.map A.toLinearMap
  let L₁ := (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range.map A.toLinearMap
  have hMap (b : Bool) : mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F e p₀ p₁ d b =
      (ite (b = true) L₁ L₀).map e.toLinearMap := by
    cases b <;> simp only [mixedStageCobordismRelativeEndpointPlanes, L₀, L₁, Bool.false_eq_true,
      ite_false, ite_true, ← Submodule.map_comp] <;> rfl
  dsimp only
  rw [hMap false, hMap true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ← hMeas]
  exact ⟨h₀.map_transport, h₁.map_transport, Submodule.disjoint_map e.injective hT⟩

/-- Each actual common point gives a single unitary for both of its exact
native end planes after independent measured normalization. -/
theorem exists_mixedStageCobordismRelativeEndpointPlaneUnitary
    (a b : H n ≃L[ℂ] (Fₘ D))
    (he : mixedStageCobordismRelativeRoundReadout D F (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a)))
    (hf : mixedStageCobordismRelativeRoundReadout D G (f.trans (mixedStageCobordismRelativeEndpointRealReadout D b)))
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hUV : ∀ d : Bool, u (End d) = v (End d))
    (heω : ∀ (d : Bool) x y, (inner ℂ (e x) (e y)).im =
      form.eval₂ (u (End d)) (F.frame (End d) x) (F.frame (End d) y))
    (hfω : ∀ (d : Bool) x y, (inner ℂ (f x) (f y)).im =
      form.eval₂ (v (End d)) (G.frame (End d) x) (G.frame (End d) y)) :
    ∃ U : Bool → Matrix.unitaryGroup (Fin n) ℂ, ∀ d side,
      (mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F e p₀ p₁ d side).map
        ((UnitaryGroup.toLinearIsometryEquiv (U d)).toLinearEquiv.restrictScalars ℝ).toLinearMap =
      mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ G f p₀ p₁ d side := by
  choose U hU using fun d ↦ exists_mixedStageCobordismRelativeUnitaryComparison D F G (End d) (End d)
    e f a b he hf (hUV d) form (heω d) (hfω d)
  refine ⟨U, fun d side ↦ ?_⟩
  let V := (UnitaryGroup.toLinearIsometryEquiv (U d)).toContinuousLinearEquiv
  let L : Submodule ℝ (Rₘ D) := ite (side = true)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range)
    (show Submodule ℝ (Rₘ D) from (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range)
  have h := mixedStageCobordismRelativeComparison_map_plane D F G (End d) (End d) e f V (hU d) L
  rw [Submodule.comap_equiv_eq_map_symm (F.frame (End d)).toLinearEquiv,
    Submodule.comap_equiv_eq_map_symm (G.frame (End d)).toLinearEquiv] at h
  change (L.map ((F.frame (End d)).symm.trans e).toLinearMap).map (V.toLinearMap.restrictScalars ℝ) =
    L.map ((G.frame (End d)).symm.trans f).toLinearMap
  have hFE : ((F.frame (End d)).symm.trans e).toLinearMap =
      e.toLinearMap.comp (F.frame (End d)).symm.toLinearEquiv.toLinearMap := rfl
  have hGE : ((G.frame (End d)).symm.trans f).toLinearMap =
      f.toLinearMap.comp (G.frame (End d)).symm.toLinearEquiv.toLinearMap := rfl
  rw [hFE, hGE, Submodule.map_comp, Submodule.map_comp]
  exact h

/-- A common positive round inverse gap for the two genuine transverse
pairs, irrespective of how either strip twists in the interior. -/
theorem exists_mixedStageCobordismRelativeEndpointPlaneGap
    (Ω : SymplecticForm (H n)) (hΩ : Ω.Compatible (AlmostComplexStructure.ofComplexModule (H n)))
    (Q : Bool → Bool → Submodule ℝ (H n))
    (hLag : ∀ d b, Ω.IsLagrangian (Q d b)) (hT : ∀ d, Disjoint (Q d false) (Q d true)) :
    ∃ ε > (0 : ℝ), ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal n) η (fun b _ ↦ Q d b) 4).IsInvertible := by
  have h (d : Bool) := exists_smallWeight_stripConstantPrincipal_isInvertible hΩ (hLag d false) (hLag d true) (hT d)
  choose ε hε hInv using h
  refine ⟨min (ε false) (ε true), lt_min (hε false) (hε true), fun d η hη ↦ ?_⟩
  have hη' : |η| < ε d := hη.trans_le (by cases d; exact min_le_left _ _; exact min_le_right _ _)
  have hP : (fun b : Bool ↦ fun _ : ℝ ↦ ite (b = true) (Q d true) (Q d false)) =
      fun b _ ↦ Q d b := by funext b s; cases b <;> rfl
  rw [← hP]
  exact hInv d η hη'

end JainFirst.Pairwise
