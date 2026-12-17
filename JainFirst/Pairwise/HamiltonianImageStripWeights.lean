module

public import JainFirst.Pairwise.HamiltonianImageStripCarriers
public import JainFirst.Pairwise.ClockedSquareCoefficientGauge
public import JainFirst.Pairwise.HomeomorphCoefficientTransport
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Topology.Category.TopPair

/-!
# Transported brane weights on the actual Hamiltonian image strips

The lower brane is pulled back along the inverse time-one map and the
upper brane is unchanged. The actual strip coefficients before and after
straightening differ by a single additive endpoint gauge.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}

local notation "T" => ChordInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual endpoint homeomorphism of the original Hamiltonian flow. -/
@[expose] def chordTimeOneHomeomorph : M ≃ₜ M where
  toFun := chordFlow P 0 1
  invFun := chordFlow P 1 0
  left_inv x := (chordFlow_trans P hω.isNondegenerate 0 1 0 x).trans (chordFlow_self P 0 x)
  right_inv x := (chordFlow_trans P hω.isNondegenerate 1 0 1 x).trans (chordFlow_self P 1 x)
  continuous_toFun := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
    ((continuous_const (y := ((0 : ℝ), (1 : ℝ)))).prodMk continuous_id)
  continuous_invFun := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
    ((continuous_const (y := ((1 : ℝ), (0 : ℝ)))).prodMk continuous_id)

omit [I.Boundaryless] in
/-- The displayed homeomorphism is homotopic to the identity along the flow. -/
theorem chordTimeOneHomotopic :
    ContinuousMap.Homotopic (ContinuousMap.id M) (chordTimeOneHomeomorph P hω : C(M, M)) :=
  ⟨{
    toFun p := chordFlow P 0 p.1.val p.2
    continuous_toFun := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    map_zero_left x := chordFlow_self P 0 x
    map_one_left _ := rfl }⟩

private def finalFrameClock : Bool → T := Bool.rec 0 1

private def finalFrameClockedMap : C(T × M, M) where
  toFun p := chordFlow P p.1.val 1 p.2
  continuous_toFun := (chordFlow_contMDiff P hω.isNondegenerate).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)

variable {C : Type} [AddCommGroup C]
variable {χ : CohomologyTwo (ModuleCat.of ℤ C) (TopCat.of M)}

/-- The two original branes, keeping the labels distinct even at a self-pair. -/
def stripBoundaryBranes (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ) :
    ∀ b : Bool, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (stripLabels L₀ L₁ b)) (ModuleCat.of ℤ C) χ
  | false => β₀
  | true => β₁

/-- The actual lower image brane paired with the original upper brane. -/
def chordFinalFrameBranes (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ) :
    ∀ b : Bool, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of M) (stripLabels (chordFinalLower P L₀) L₁ b)) (ModuleCat.of ℤ C) χ :=
  stripBoundaryBranes (L₀ := chordFinalLower P L₀)
    (CoefficientTransport.imageBrane L₀ (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) β₀) β₁

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
private theorem nativeStrip_polygonClass_eq_signedSquare {D : StripData form}
    {x y : HamiltonianChord D L₀ L₁} (u : Strip D x y) :
    u.polygonClass = signedSquareClass (stripLabels L₀ L₁) false true
      u.map u.atLower u.atUpper := rfl

/-- The transported character differs on every actual strip by one and the
same endpoint gauge. The lower time-one image is weighted by the inverse
pair map, not by an independently selected brane. -/
theorem exists_chordFinalFrameStrip_endpoint_gauge [SimplyConnectedSpace M]
    (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ) :
    ∃ gauge : HamiltonianChord P L₀ L₁ → C, ∀ {x y : HamiltonianChord P L₀ L₁}
        (u : Strip P x y),
      PolygonClass.evaluate (X := TopCat.of M) (stripLabels (chordFinalLower P L₀) L₁)
        (chordFinalFrameBranes P hω β₀ β₁) (chordFinalFrameStrip hω u).polygonClass -
      PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ L₁)
        (stripBoundaryBranes β₀ β₁) u.polygonClass = gauge x - gauge y := by
  let L := stripLabels L₀ L₁
  let K := stripLabels (chordFinalLower P L₀) L₁
  let f := finalFrameClockedMap P hω
  have hf (j : Bool) (x : M) (hx : x ∈ L j) : f (finalFrameClock j, x) ∈ K j := by
    cases j
    · exact ⟨x, hx, rfl⟩
    · change x ∈ L₁ at hx
      change chordFlow P 1 1 x ∈ L₁
      simpa only [chordFlow_self] using hx
  let old := PolygonClass.evaluate (X := TopCat.of M) L (stripBoundaryBranes β₀ β₁)
  let new := PolygonClass.evaluate (X := TopCat.of M) K (chordFinalFrameBranes P hω β₀ β₁)
  have hdisc (j : Bool) (d : ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of M) K j (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L j) (B' := K j) (clockedSlice finalFrameClock f j)
          (clockedSlice_mapsTo finalFrameClock L id K id f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of M) L j d) := by
    unfold old new
    rw [PolygonClass.evaluate_disc, PolygonClass.evaluate_disc]
    cases j
    · let i := CoefficientTransport.imagePairIso L₀ (chordTimeOneHomeomorph P hω)
      have he : TopPair.ofSubsetMap (B := L false) (B' := K false)
          (clockedSlice finalFrameClock f false)
          (clockedSlice_mapsTo finalFrameClock L id K id f hf false) = i.hom := by
        ext t : 2 <;> rfl
      rw [he]
      change (CoefficientTransport.imageBrane L₀ (chordTimeOneHomeomorph P hω)
        (chordTimeOneHomotopic P hω) β₀).evaluate
        (TopPair.singularHomologyMap i.hom Zₘ 2 d) = β₀.evaluate d
      rw [CoefficientTransport.imageBrane_evaluate]
      apply congrArg β₀.evaluate
      change (TopPair.singularHomologyMap i.hom Zₘ 2 ≫
        TopPair.singularHomologyMap i.inv Zₘ 2) d = d
      rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id, ModuleCat.id_apply]
    · have he : TopPair.ofSubsetMap (B := L true) (B' := K true)
          (clockedSlice finalFrameClock f true)
          (clockedSlice_mapsTo finalFrameClock L id K id f hf true) =
          𝟙 (TopPair.ofSubset (X := TopCat.of M) L₁) := by
        ext t : 2
        · apply Subtype.ext
          change chordFlow P 1 1 t.1 = t.1
          exact chordFlow_self P 1 t.1
        · change chordFlow P 1 1 t = t
          exact chordFlow_self P 1 t
      rw [he]
      change β₁.evaluate (TopPair.singularHomologyMap
        (𝟙 (TopPair.ofSubset (X := TopCat.of M) L₁)) Zₘ 2 d) = β₁.evaluate d
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  let x₀ : M := Classical.choice inferInstance
  obtain ⟨gauge, hg⟩ := exists_clockedSquare_endpoint_gauge finalFrameClock L id K id f hf
    false true rfl rfl x₀ old new hdisc (fun (x : HamiltonianChord P L₀ L₁) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)
  refine ⟨gauge, fun {x y} u ↦ ?_⟩
  have h := hg x y u.map u.atLower u.atUpper
    (ContinuousMap.ext u.atInput) (ContinuousMap.ext u.atOutput)
  rw [nativeStrip_polygonClass_eq_signedSquare (chordFinalFrameStrip hω u),
    nativeStrip_polygonClass_eq_signedSquare u]
  exact h

end JainFirst.Floer.V4
