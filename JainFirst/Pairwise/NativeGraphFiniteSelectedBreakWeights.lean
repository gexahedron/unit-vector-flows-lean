module

public import JainFirst.Pairwise.NativeGraphSelectedBreakWeights
public import JainFirst.Floer.NativeStripFiniteSelectedConservation
public import JainFirst.Floer.NativeStripEmptySelected
import all JainFirst.Pairwise.NativeGraphSelectedBreakWeights
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips

/-!
# Original Laurent monomials of arbitrary finite selected graph-stage levels

At one genuinely selected datum, all bubble-free selected profiles yield
the exact total energy limit and ordinary product of native unit monomials.
The product ranges over every level. With no profiles, the original strip
is eventually stationary and its empty coefficient product is exactly one.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "inclS" => sphereProductInclusion D
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s

private theorem unit_zpow_finset_sum {ι K : Type} [CommMonoid K]
    (a : Kˣ) (s : Finset ι) (k : ι → ℤ) :
    a ^ (∑ i ∈ s, k i) = ∏ i ∈ s, a ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- The selected original graph-stage coefficient is the product over
all its actual bubble-free levels. No class/weight hypothesis is
supplied. All exponent maps use the same literal stage and labels. -/
theorem actualStage_selected_finite_energy_and_unitMonomial
    {P : StripData formS} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := (B).model) (I₁ := (C s).model)
      P (sympS).isNondegenerate (B).embedding (C s).embedding (chordFlow P 0))
    (hFinite : Finite (HamiltonianChord P G.vertexConstraint (edgeStage s)))
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {N : ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      (∀ i, R ≤ |r - c i n|) → (w n).longitudinalWindowMass r 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ {K : Type} [CommMonoid K] (f : E → Kˣ), ∀ᶠ n in atTop,
        (∏ e, f e ^ stageStripExponent G φ (w n) e) =
          ∏ i, ∏ e, f e ^ stageStripExponent G φ (p i).strip e := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  have hPoly : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (p i).strip.polygonClass := by
    cases N with
    | zero =>
      have hAll : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
          (w n).longitudinalWindowMass r 2 < ε := by
        intro ε hε
        obtain ⟨R, _, hR⟩ := hSmall ε hε
        exact hR.mono fun _ hn r ↦ hn r (fun i ↦ i.elim0)
      obtain ⟨_, hEnergy, hStationary⟩ := nativeStrip_selected_empty_stationary
        (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D) sympS hnd
        (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm
        (actualStage_chordInitial_discrete G hFinite) w hA hAll
      refine ⟨by simpa only [Fin.sum_univ_zero] using hEnergy, ?_⟩
      exact hStationary.mono fun n hn ↦ (stationaryStrip_polygonClass_zero (w n) hn).trans
        (Fin.sum_univ_zero _).symm
    | succ N =>
      obtain ⟨retracts⟩ := exists_stageSquareNeighborhoodRetracts G φ s
      exact nativeStrip_selected_finite_class_energy (sphereProductInclusion_isometry D)
        (sphereProductInclusion_isImmersion D) sympS hnd (range_vertexBraneParam G φ).symm
        (range_nativeStageParam s).symm (actualStage_chordInitial_discrete G hFinite) retracts
        hA p hOrder hSmall hZ
  obtain ⟨hE, hClass⟩ := hPoly
  refine ⟨hE, fun {K} _ f ↦ ?_⟩
  filter_upwards [hClass] with n hn
  unfold stageStripExponent
  rw [hn, map_sum, ← Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_apply]
  exact unit_zpow_finset_sum (f e) Finset.univ _

/-- The actual selected extraction used above exists for every bounded
sequence at a literal stage. When that same extraction contains no
concentration point, its shared subsequence already has the full energy
limit and native weight product, without any further choices of profiles. -/
theorem exists_actualStage_selected_finite_weighted_profiles
    (P : StripData formS) (s : Finset E)
    (hnd : NondegeneratePair (I₀ := (B).model) (I₁ := (C s).model)
      P (sympS).isNondegenerate (B).embedding (C s).embedding (chordFlow P 0))
    (hFinite : Finite (HamiltonianChord P G.vertexConstraint (edgeStage s))) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
      (w : ℕ → Strip P input output) {A : ℝ}, (∀ n, (w n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
        (p : ∀ i, ActualStageSelectedProfile G (w ∘ σ) (c i) χ),
        StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        ((∀ i, (p i).concentration = ∅) →
          Tendsto (fun n ↦ (w (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
          ∀ {K : Type} [CommMonoid K] (f : E → Kˣ), ∀ᶠ n in atTop,
            (∏ e, f e ^ stageStripExponent G φ (w (σ n)) e) =
              ∏ i, ∏ e, f e ^ stageStripExponent G φ (p i).strip e) := by
  obtain ⟨χ, hχ, hSelection⟩ := exists_actualStage_selected_strip_profiles G φ P s hnd hFinite
  refine ⟨χ, hχ, ?_⟩
  intro input output w A hA
  obtain ⟨N, σ, c, hσ, hN, hOrder, _, hProfiles, hSmall⟩ := hSelection w hA
  let p (i : Fin N) := Classical.choice (hProfiles i)
  exact ⟨N, σ, c, p, hσ, hN, hOrder, fun hZ ↦
    actualStage_selected_finite_energy_and_unitMonomial G φ hnd hFinite
      (w := w ∘ σ) (fun n ↦ hA (σ n)) p hOrder hSmall hZ⟩

end JainFirst.Pairwise.GraphCoefficients
