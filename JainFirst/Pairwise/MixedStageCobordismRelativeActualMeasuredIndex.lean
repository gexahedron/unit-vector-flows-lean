module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds
public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex

/-!
# The signed native integer of the actual zero-H round boundary models

The loop is constructed from the same labelled strips and tangent planes
as the measured analytical model. Common native chord points provide
unitary comparisons, true Lagrangian end pairs and a derived positive
round inverse gap. The statement concerns the constant round principal
with the original curved traces, not a purported identification of the
original time-dependent principal with that constant one.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 175000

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
local notation "mid" => stripTransportMidpoint
local notation "End" d:max => (edge d, mid)

local instance mixedStageCobordismRelativeActualMeasuredExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- The measured trace is obtained by mapping the actual native trace
through the fixed real model equivalence, without altering the strip. -/
def mixedStageCobordismRelativeMeasuredTracePlanes {n : ℕ} {u : C(Square, (Xₘ D))}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : (Rₘ D) ≃L[ℝ] H n) (hu₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (hu₁ : ∀ s, u (s, chordFinish) ∈ range j₁) (b : Bool) (s : ℝ) : Submodule ℝ (H n) :=
  (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame hu₀ hu₁ b s).map e.toLinearMap

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P))
  (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)), C.plane false ⟨j₀ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)), C.plane true ⟨j₁ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {form : SmoothTwoForm (Iₘ D) (Xₘ D)} {data : JainFirst.Floer.StripData form}
  {input output : HamiltonianChord data (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)}
  (u v : Strip data input output)
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
  (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v.map)

local notation "u₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u.map (s, chordStart) ∈ S) (hj₀)) (u.atLower s))
local notation "u₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u.map (s, chordFinish) ∈ S) (hj₁)) (u.atUpper s))
local notation "v₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v.map (s, chordStart) ∈ S) (hj₀)) (v.atLower s))
local notation "v₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v.map (s, chordFinish) ∈ S) (hj₁)) (v.atUpper s))
local notation "Ref" => mixedStageCobordismRelativeReference D

include hC₀ hC₁ in
/-- For sufficiently small nonnegative weight, the measured round index
difference of two actual fixed zero-H strips is the signed native Maslov
integer. Neither a boundary loop, an end unitary, an inverse gap nor any
index identity is a premise. The remaining analytic input is the two
Fredholm/decay models of the original curved trace planes. -/
theorem exists_mixedStageCobordismRelativeActualMeasuredIndex_eq_native {n : ℕ}
    (e f : (Rₘ D) ≃L[ℝ] H (n + 1)) (a b : H (n + 1) ≃L[ℂ] (Fₘ D))
    (he : mixedStageCobordismRelativeRoundReadout D F (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a)))
    (hf : mixedStageCobordismRelativeRoundReadout D G (f.trans (mixedStageCobordismRelativeEndpointRealReadout D b)))
    (hH : ∀ t x, data.hamiltonian (t, x) = 0)
    (hF : ∀ (d : Bool) t, F.matrix (edge d, t) = F.matrix (End d))
    (hG : ∀ (d : Bool) t, G.matrix (edge d, t) = G.matrix (End d))
    (hσ : form.IsNondegenerate) (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (heω : ∀ (q : Square) x y, (inner ℂ (e x) (e y)).im =
      form.eval₂ (u.map q) (F.frame q x) (F.frame q y))
    (hfω : ∀ (q : Square) x y, (inner ℂ (f x) (f y)).im =
      form.eval₂ (v.map q) (G.frame q x) (G.frame q y))
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ d : Bool, j₀ (p₀ d) = u.map (End d))
    (hp₁ : ∀ d : Bool, j₁ (p₁ d) = u.map (End d))
    (ht : ∀ d, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ d)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ d)).range)
    (Ω₀ Ω₁ : SymplecticForm (H (n + 1)))
    (hΩ₀ : ∀ x y, (inner ℂ x y).im = Ω₀ x y) (hΩ₁ : ∀ x y, (inner ℂ x y).im = Ω₁ x y)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1)))) :
    let P₀ := mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F e u₀ u₁
    let P₁ := mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ G f v₀ v₁
    let Q₀ := mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ F e p₀ p₁
    let Q₁ := mixedStageCobordismRelativeEndpointPlanes D j₀ j₁ G f p₀ p₁
    ∃ ε > (0 : ℝ), ∀ {δ : ℝ}, 0 ≤ δ → δ < ε →
      StripEuclideanEndModel Ω₀ δ P₀ Q₀ → StripEuclideanEndModel Ω₁ δ P₁ Q₁ →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index =
          C.maslov (mixedStageCobordismClosedStripDifference hR profile P rest u v) := by
  intro P₀ P₁ Q₀ Q₁
  have hUV (d : Bool) : u.map (End d) = v.map (End d) := by
    cases d
    · exact (u.atOutput mid).trans (v.atOutput mid).symm
    · exact (u.atInput mid).trans (v.atInput mid).symm
  have hE₀ (d : Bool) := mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint D j₀ j₁ F e
    hσ hL₀ hL₁ d (hp₀ d) (hp₁ d) (ht d) Ω₀ hΩ₀ (heω (End d))
  have hE₁ (d : Bool) := mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint D j₀ j₁ G f
    hσ hL₀ hL₁ d ((hp₀ d).trans (hUV d)) ((hp₁ d).trans (hUV d)) (ht d) Ω₁ hΩ₁ (hfω (End d))
  have hQ₀ (d j : Bool) : Ω₀.IsLagrangian (Q₀ d j) := by
    cases j
    · exact (hE₀ d).1
    · exact (hE₀ d).2.1
  have hQ₁ (d j : Bool) : Ω₁.IsLagrangian (Q₁ d j) := by
    cases j
    · exact (hE₁ d).1
    · exact (hE₁ d).2.1
  have hT (d : Bool) : Disjoint (Q₁ d false) (Q₁ d true) := (hE₁ d).2.2
  obtain ⟨U, hU⟩ := exists_mixedStageCobordismRelativeEndpointPlaneUnitary D j₀ j₁ F G e f a b he hf
    p₀ p₁ hUV (fun d ↦ heω (End d)) (fun d ↦ hfω (End d))
  obtain ⟨ε, hε, hInv⟩ := exists_mixedStageCobordismRelativeEndpointPlaneGap Ω₁ hComp₁ Q₁ hQ₁ hT
  refine ⟨ε, hε, fun {δ} hδ hδε M₀ M₁ ↦ ?_⟩
  obtain ⟨Γ, hDeg, hLoop⟩ := exists_mixedStageCobordismRelativeBoundaryLoop D j₀ j₁ hR profile P rest
    hj₀ hj₁ C hC₀ hC₁ u v F G (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a))
    (f.trans (mixedStageCobordismRelativeEndpointRealReadout D b)) he hf hH hF hG
  rw [hDeg]
  refine mixedStageCobordismRelativeMeasuredIndex_eq_nativeDegree Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁
    M₀ M₁ hQ₀ hQ₁ hT U hU hδ hδε hInv (mixedStageCobordismRelativeReference_isRealForm D) a b Γ ?_
  intro s A B hA hB
  apply hLoop s A B
  · intro j
    rw [hA]
    change ((cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u₀ u₁ j s).map e.toLinearMap).map
      (a.toLinearMap.restrictScalars ℝ) = _
    exact (Submodule.map_comp e.toLinearMap (a.toLinearMap.restrictScalars ℝ) _).symm
  · intro j
    rw [hB]
    change ((cobordismFixedBoundaryTracePlanes j₀ j₁ v.map G.frame v₀ v₁ j s).map f.toLinearMap).map
      (b.toLinearMap.restrictScalars ℝ) = _
    exact (Submodule.map_comp f.toLinearMap (b.toLinearMap.restrictScalars ℝ) _).symm

end JainFirst.Pairwise
