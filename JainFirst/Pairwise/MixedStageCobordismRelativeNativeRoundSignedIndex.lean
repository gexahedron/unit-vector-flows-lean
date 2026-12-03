module

public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection
public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# The signed native integer of the genuine fixed-boundary round references

The actual trace and common ends determine the real measurements.
For these two exact operators, the signed integer is the closed physical
determinant winding and the sum of the two literal ordinary disc classes.
Fredholmness is the independently verified input from each native section,
not a hypothesis about either relative index or its geometric value.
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

local instance mixedStageCobordismRelativeNativeRoundSignedExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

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

/-- Read a literal native boundary membership in its supplied embedding range. -/
theorem mixedStageCobordismRelative_mem_range_of_eq {N M : Type} (j : N → M)
    {B : Set M} (h : range j = B) {x : M} (hx : x ∈ B) : x ∈ range j :=
  h.symm ▸ hx

/-- The literal signed determinant and two labelled ordinary classes of
the original same-ended strips, evaluated at the indicated integer. -/
@[expose] def MixedStageCobordismRelativeActualClassIndexReadout (k : ℤ) : Prop :=
  k = C.maslov (mixedStageCobordismClosedStripDifference hR profile P rest u v) ∧
  ∃ (a : DiscClass (M := Xₘ D) (cobordismFixedBoundaryLower profile P)) (b : DiscClass (M := Xₘ D) (cobordismFixedBoundaryUpper hR rest)),
    u.polygonClass - v.polygonClass =
      PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)) false a +
      PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)) true b ∧
    k = C.discMaslov false a + C.discMaslov true b

/-- The exact constant round operator in the chosen native physical
frame and the same completed literal moving-boundary domain. -/
@[expose] def mixedStageCobordismRelativeNativeRoundOperator
    {w : C(Square, (Xₘ D))}
    (Ew : CobordismFixedBoundaryAmbientFrame (actualInclusion D) w)
    (h₀ : ∀ s, w (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, w (s,chordFinish) ∈ range j₁) (δ : ℝ) :=
  stripConstantPrincipal (V := (Rₘ D))
    (mixedStageCobordismRelativeCommonRound D Ew).toLinearMap.toContinuousLinearMap δ
    (cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ w Ew.frame h₀ h₁) 4

include hj₀ hj₁ hC₀ hC₁

/-- The true fixed native round principal operators have the signed
Maslov index difference once both Fredholm properties are provided by
their actual weighted sections. -/
theorem exists_mixedStageCobordismRelativeNativeRoundIndex_eq_disc
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hσ : (nativeForm D).IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range)
    (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
    (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
    (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
    (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      (mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ F hU₀ hU₁ δ).IsFredholm →
      (mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ G hV₀ hV₁ δ).IsFredholm →
      MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v
        ((mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ F hU₀ hU₁ δ).index -
         (mixedStageCobordismRelativeNativeRoundOperator D j₀ j₁ G hV₀ hV₁ δ).index) := by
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
  obtain ⟨n,g,h,a,b,Ω,_,_,_,hg,hh,hΩ,hΩC,hJg,hJh,hgω,hhω⟩ :=
    exists_mixedStageCobordismRelativePairedEuclideanNormalForm D F G PF.e PG.e PF.round PG.round PF.area PG.area
  have hMeasuredData := exists_mixedStageCobordismRelativeActualMeasuredIndex_eq_native
    (B₀ := B₀) (B₁ := B₁) (H₀ := H₀) (H₁ := H₁) (N₀ := N₀) (N₁ := N₁)
    (I₀ := I₀) (I₁ := I₁) (R := R) (form := nativeForm D) (data := A)
    (input := input) (output := output) (n := n)
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ u v F G g h a b hg hh hZero
    (fun (d : Bool) t ↦ (PF.matrix d).1 t) (fun (d : Bool) t ↦ (PG.matrix d).1 t)
    hσ hL₀ hL₁ hgω hhω p₀ p₁ hp₀ hp₁ hTrans Ω Ω hΩ hΩ hΩC hΩC
  obtain ⟨εM,hεM,hMeasured⟩ := hMeasuredData
  refine ⟨εM,hεM,fun δ hδ hδε hRound₀ hRound₁ ↦ ?_⟩
  let J₀ : (Rₘ D) →L[ℝ] (Rₘ D) := (mixedStageCobordismRelativeCommonRound D F).toLinearMap.toContinuousLinearMap
  let J₁ : (Rₘ D) →L[ℝ] (Rₘ D) := (mixedStageCobordismRelativeCommonRound D G).toLinearMap.toContinuousLinearMap
  let P₀ : Bool → ℝ → Submodule ℝ (Rₘ D) :=
    cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ u.map F.frame hU₀ hU₁
  let P₁ : Bool → ℝ → Submodule ℝ (Rₘ D) :=
    cobordismFixedBoundaryTracePlanes (E := (Rₘ D)) (I := (Iₘ D)) (M := (Xₘ D)) j₀ j₁ v.map G.frame hV₀ hV₁
  let Je := stripEuclideanPrincipal (n + 1)
  have hJ₀ (x : Rₘ D) : g (J₀ x) = Je (g x) := (hJg x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hJ₁ (x : Rₘ D) : h (J₁ x) = Je (h x) := (hJh x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  obtain ⟨⟨M₀⟩,hM₀⟩ := exists_mixedStageCobordismRelativeActualMeasuredModel D j₀ j₁ F (n := n) g Ω hσ hΩ hgω
    hL₀ hL₁ hU₀ hU₁ u.smooth PF.rate_pos (hFace u) PF.readout PF.matrix p₀ p₁ hp₀ hp₁ J₀ hJ₀ δ hRound₀
  obtain ⟨⟨M₁⟩,hM₁⟩ := exists_mixedStageCobordismRelativeActualMeasuredModel D j₀ j₁ G (n := n) h Ω hσ hΩ hhω
    hL₀ hL₁ hV₀ hV₁ v.smooth PG.rate_pos (hFace v) PG.readout PG.matrix p₀ p₁ hq₀ hq₁ J₁ hJ₁ δ hRound₁
  have hSigned : (stripConstantPrincipal (V := (Rₘ D)) J₀ δ P₀ 4).index - (stripConstantPrincipal (V := (Rₘ D)) J₁ δ P₁ 4).index =
      C.maslov (mixedStageCobordismClosedStripDifference hR profile P rest u v) :=
    (congrArg₂ (fun x y : ℤ ↦ x - y) hM₀.symm hM₁.symm).trans (hMeasured hδ hδε M₀ M₁)
  obtain ⟨a',b',hClass,hMaslov⟩ := exists_mixedStageCobordismRelativeDiscMaslovSum D hR profile P rest C u v
  exact ⟨hSigned,a',b',hClass,hSigned.trans hMaslov⟩

end JainFirst.Pairwise
