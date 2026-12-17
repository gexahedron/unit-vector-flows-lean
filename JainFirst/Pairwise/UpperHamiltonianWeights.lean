module

public import JainFirst.Pairwise.UpperHamiltonianStrips
public import JainFirst.Pairwise.HamiltonianImageNativeCounts
import all JainFirst.Pairwise.UpperHamiltonianStrips
import all JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.Pairwise.HamiltonianImageNativeCounts
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Topology.Category.TopPair

/-!
# Integral weights under upper transport

The upper brane comes from the same time-one map as the paths. The
time-dependent map induces a single endpoint correction on all fibres.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold BigOperators Classical

namespace JainFirst.Floer.V4.UpperTransport

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}

local notation "T" => ChordInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def upperClock : Bool → T := Bool.rec 0 1

private def clockedUpper : C(T × M, M) where
  toFun p := chordFlow A 0 p.1.val p.2
  continuous_toFun := (chordFlow_contMDiff A hω.isNondegenerate).continuous.comp
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

variable {C : Type} [AddCommGroup C] {χ : CohomologyTwo (ModuleCat.of ℤ C) (TopCat.of M)}
  (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
  (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ)

local notation "U" => chordFlow A 0 1 '' L₁

/-- Pull back the original upper brane by the actual inverse pair map. -/
def movedBrane : BackgroundBrane
    (TopPair.ofSubset (X := TopCat.of M) U) (ModuleCat.of ℤ C) χ :=
  CoefficientTransport.imageBrane L₁ (chordTimeOneHomeomorph A hω)
    (chordTimeOneHomotopic A hω) β₁

theorem upper_endpoint_gauge [SimplyConnectedSpace M] :
    ∃ gauge : HamiltonianChord P L₀ L₁ → C, ∀ {x y : HamiltonianChord P L₀ L₁}
        (u : Strip P x y),
      PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ U)
        (stripBoundaryBranes β₀ (movedBrane A hω β₁)) (upperStrip A hω u).polygonClass -
      PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ L₁)
        (stripBoundaryBranes β₀ β₁) u.polygonClass = gauge x - gauge y := by
  let L := stripLabels L₀ L₁
  let K := stripLabels L₀ U
  let f := clockedUpper A hω
  have hf (j : Bool) (x : M) (hx : x ∈ L j) : f (upperClock j, x) ∈ K j := by
    cases j
    · change x ∈ L₀ at hx
      change chordFlow A 0 0 x ∈ L₀
      simpa only [chordFlow_self] using hx
    · exact ⟨x, hx, rfl⟩
  let old := PolygonClass.evaluate (X := TopCat.of M) L (stripBoundaryBranes β₀ β₁)
  let new := PolygonClass.evaluate (X := TopCat.of M) K
    (stripBoundaryBranes β₀ (movedBrane A hω β₁))
  have hdisc (j : Bool) (d : ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of M) K j (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L j) (B' := K j) (clockedSlice upperClock f j)
          (clockedSlice_mapsTo upperClock L id K id f hf j)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of M) L j d) := by
    unfold old new
    rw [PolygonClass.evaluate_disc, PolygonClass.evaluate_disc]
    cases j
    · have he : TopPair.ofSubsetMap (B := L false) (B' := K false)
          (clockedSlice upperClock f false)
          (clockedSlice_mapsTo upperClock L id K id f hf false) =
          𝟙 (TopPair.ofSubset (X := TopCat.of M) L₀) := by
        ext t : 2
        · apply Subtype.ext
          change chordFlow A 0 0 t.1 = t.1
          exact chordFlow_self A 0 t.1
        · change chordFlow A 0 0 t = t
          exact chordFlow_self A 0 t
      rw [he]
      change β₀.evaluate (TopPair.singularHomologyMap
        (𝟙 (TopPair.ofSubset (X := TopCat.of M) L₀)) Zₘ 2 d) = β₀.evaluate d
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
    · let i := CoefficientTransport.imagePairIso L₁ (chordTimeOneHomeomorph A hω)
      have he : TopPair.ofSubsetMap (B := L true) (B' := K true)
          (clockedSlice upperClock f true)
          (clockedSlice_mapsTo upperClock L id K id f hf true) = i.hom := by
        ext t : 2 <;> rfl
      rw [he]
      change (CoefficientTransport.imageBrane L₁ (chordTimeOneHomeomorph A hω)
        (chordTimeOneHomotopic A hω) β₁).evaluate
        (TopPair.singularHomologyMap i.hom Zₘ 2 d) = β₁.evaluate d
      rw [CoefficientTransport.imageBrane_evaluate]
      apply congrArg β₁.evaluate
      change (TopPair.singularHomologyMap i.hom Zₘ 2 ≫
        TopPair.singularHomologyMap i.inv Zₘ 2) d = d
      rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  let x₀ : M := Classical.choice inferInstance
  obtain ⟨gauge, hg⟩ := exists_clockedSquare_endpoint_gauge upperClock L id K id f hf
    false true rfl rfl x₀ old new hdisc (fun (x : HamiltonianChord P L₀ L₁) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)
  refine ⟨gauge, fun {x y} u ↦ ?_⟩
  have h := hg x y u.map u.atLower u.atUpper
    (ContinuousMap.ext u.atInput) (ContinuousMap.ext u.atOutput)
  rw [nativeStrip_polygonClass_eq_signedSquare (upperStrip A hω u),
    nativeStrip_polygonClass_eq_signedSquare u]
  exact h


variable [SimplyConnectedSpace M]

def upperGauge : HamiltonianChord P L₀ L₁ → C :=
  (upper_endpoint_gauge A P hω β₀ β₁).choose

theorem upperModuli_evaluation {x y : HamiltonianChord P L₀ L₁} (q : StripModuli x y) :
    nativeBraneModuliEvaluation β₀ (movedBrane A hω β₁) (upperModuliHomeomorph A hω q) -
      nativeBraneModuliEvaluation β₀ β₁ q =
        upperGauge A P hω β₀ β₁ x - upperGauge A P hω β₀ β₁ y := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [upperModuliHomeomorph_mk]
    exact (upper_endpoint_gauge A P hω β₀ β₁).choose_spec u.val

variable {k : Type} [CommRing k]

/-- The diagonal factor is independent of the chosen representative and
uses the original coefficient character. -/
theorem upper_count (x y : HamiltonianChord P L₀ L₁)
    [Fintype (SplitProduct.IsolatedStrip x y)]
    [Fintype (SplitProduct.IsolatedStrip (upperChordEquiv A P hω x) (upperChordEquiv A P hω y))]
    (weight : Multiplicative C →* kˣ) :
    nativeBraneIsolatedCount β₀ (movedBrane A hω β₁)
      (x := upperChordEquiv A P hω x) (y := upperChordEquiv A P hω y) weight =
      (weight (Multiplicative.ofAdd (upperGauge A P hω β₀ β₁ x -
        upperGauge A P hω β₀ β₁ y)) : k) *
        nativeBraneIsolatedCount β₀ β₁ (x := x) (y := y) weight := by
  let e := (upperIsolatedHomeomorph A hω (input := x) (output := y)).toEquiv
  unfold nativeBraneIsolatedCount
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have he := sub_eq_iff_eq_add.mp (upperModuli_evaluation A P hω β₀ β₁ q.val)
  change (weight (Multiplicative.ofAdd (nativeBraneModuliEvaluation β₀ (movedBrane A hω β₁)
    (upperModuliHomeomorph A hω q.val))) : k) = _
  rw [he, ofAdd_add, map_mul, Units.val_mul]

end JainFirst.Floer.V4.UpperTransport
