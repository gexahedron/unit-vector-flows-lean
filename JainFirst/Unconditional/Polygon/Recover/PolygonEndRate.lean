module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonPreferredEndC1
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowEnergy
public import JainFirst.Floer.HarmonicEndSideLabels
public import JainFirst.NativeInterface.V2.BlockSeedEndGeometry
public import JainFirst.NativeInterface.V2.BlockPolygonSourceTransport
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Rate bookkeeping on the ends of native polygons of the selected geometry (package R2.1)

Source: Robbin–Salamon 2001, Theorems A–B (exponential convergence of finite-energy holomorphic
half-strips to a nondegenerate chord, with derivatives, at every rate below the spectral gap);
Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8i (the weight of the Sobolev completions
is taken below the gap, so solutions lie in the weighted spaces).

* `roundGraphPolygonEnd_decay_of_rate`: for any Floer geometry with the height Hamiltonian, round
  near its chords and with matching ends, every end of every native polygon satisfies the `C¹`
  bound `C e^{-κ|s|}` (straightened coordinates `chordFlowRawEnd`, any chart centred at the chord
  start) at EVERY rate `κ < γ`, where `γ` is any rate with `Recover.HeightHalfStripRate G φ γ`:
  the rate does not depend on the polygon, its domain or its seed (same witness as the weight).
* `exists_selectedPolygonEnd_rate`: one `γ` with `δ⋆ < γ` (`selectedWeight_heightEndRateFacts`, spec
  v1.5) such that every end of every native polygon of `selectedGeometry G φ a`, for every seed `a`
  and every polygon domain, decays at every `κ < γ`. This covers the reference polygon of a chart
  and every nearby polygon.
* `selectedEnd_transport_eq`: after domain transport by the normalized harmonic source, the end map
  of a transported polygon is literally the end map of the polygon on its own domain
  (`blockFloerGeometry_harmonicSourceTransport_end`), so the same bound holds after transport.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Label" => Option V2.Label
local notation "L" Y => V2.decoratedLabels G Y
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "T" => Icc (0 : ℝ) 1
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Λ" => V5.Native.HamiltonianSeedParameters

theorem prod_univ_Icc_eq_closedStrip : Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) = closedStrip := by
  ext q
  exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨mem_univ _, hq⟩⟩

section Generic

variable (A : FloerGeometry (I := sphereProductModel (Dart E)) (form := sphereProductForm (Dart E))
    (V2.decoratedLabels G))
  (hA : A.MatchesEnds)
  (hH : ∀ X Y : Option V2.Label,
    (A.pairData X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G A.pairData)
  {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set (Dart E → UnitSphere)}
  {ends : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "B" => A.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (A.polygonData n X d) i)
local notation "w" => chordFlowRawEnd B (u.toFun ∘ (e))
local notation "ℓ" => endFilter (decide (i = 0))

include hA hH hRound in
/-- **The polygon end decays at every rate below a height half-strip rate** (same rate witness for
every polygon of every geometry with the height Hamiltonian, round near its chords). -/
theorem roundGraphPolygonEnd_decay_of_rate {γ : ℝ} (hγ : HeightHalfStripRate G φ γ)
    (a b : Label) (hB : (B) = A.pairData a b)
    (g : HamiltonianChord B (L a) (L b)) (hg : ends i = g.val)
    (hLower : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s, 0)) ∈ L a)
    (hUpper : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s, 1)) ∈ L b)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0)
    (κ : ℝ) (hκ : 0 < κ) (hκγ : κ < γ) :
    ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ T, (w) (s, t) ∈ ψ.source ∧
      ‖ψ ((w) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (w)) closedStrip (s, t)‖ ≤
        C * Real.exp (-κ * |s|) := by
  have hHam : (B).hamiltonian = (pair₀ a b).hamiltonian := by
    rw [hB]
    exact hH a b
  have hflow : ∀ r t y, chordFlow (B) r t y = chordFlow (pair₀ a b) r t y := by
    intro r t y
    unfold chordFlow chordVectorField
    rw [hHam]
  let gH : HamiltonianChord (I := Iₛ) (pair₀ a b) (L a) (L b) :=
    ⟨g.val, by rw [← hHam]; exact g.property⟩
  have hcr := eventually_roundGraphPolygonEnd_round_cr_closed G φ A hA hH hRound X d u i a b hB g hg
  have hlim := polygonEndFlow_tendsto A (hσ).isNondegenerate X d u i g hg
  have hup : ∀ s, (if i = 0 then s ≤ -1 else 1 ≤ s) →
      chordFlow (pair₀ a b) 0 1 ((w) (s, 1)) ∈ L b := by
    intro s hs
    rw [← hflow]
    change chordFlow (B) 0 1 (chordFlow (B) 1 0 (u.toFun ((e) (s, 1)))) ∈ L b
    rw [chordFlow_trans (B) (hσ).isNondegenerate, chordFlow_self]
    exact hUpper s hs
  have hlow : ∀ s, (if i = 0 then s ≤ -1 else 1 ≤ s) → (w) (s, 0) ∈ L a := by
    intro s hs
    simpa only [chordFlowRawEnd, Function.comp_apply, chordFlow_self] using hLower s hs
  rw [← prod_univ_Icc_eq_closedStrip] at hcr ⊢
  by_cases hi : i = 0
  · have hℓ : (ℓ) = atBot := by simp [endFilter, hi]
    rw [hℓ] at hcr hlim ⊢
    exact hγ.2 a b gH 1 (w)
      (contMDiffOn_polygonEndFlow_negative_closed A (hσ).isNondegenerate X d u i hi zero_le_one)
      hcr (fun s hs ↦ hlow s (by simpa [hi] using hs)) (fun s hs ↦ hup s (by simpa [hi] using hs))
      hlim (integrableOn_polygonEndFlow_negative_closed A hA hσ X d u i hi zero_lt_one)
      ψ hψ hzero κ hκ hκγ
  · have hℓ : (ℓ) = atTop := by simp [endFilter, hi]
    rw [hℓ] at hcr hlim ⊢
    have hs : ContMDiffOn P Iₛ ∞ (w) (Ici 1 ×ˢ T) :=
      (contMDiffOn_polygonEndFlow A (hσ).isNondegenerate X d u i).mono (by
        intro q hq
        exact ⟨by simpa [hi] using (zero_le_one.trans hq.1), hq.2⟩)
    exact hγ.1 a b gH 1 (w) hs hcr (fun s hs ↦ hlow s (by simpa [hi] using hs))
      (fun s hs ↦ hup s (by simpa [hi] using hs)) hlim
      (integrableOn_polygonEndFlow_positive_closed A hA hσ X d u i hi zero_lt_one)
      ψ hψ hzero κ hκ hκγ

end Generic

/-! ### The selected geometry -/

local notation "δ⋆" => selectedWeight G φ

/-- **Rate bookkeeping for the selected geometry.** There is one rate `γ > δ⋆` such that every end
`i` of every native polygon `u` of `selectedGeometry G φ a` (every seed `a`, every polygon domain
`d`) whose end `i` is the chord `g` satisfies, in every chart `ψ` centred at the chord start, the
`C¹` bound `C e^{-κ|s|}` of its straightened end map at every rate `κ < γ`. -/
theorem exists_selectedPolygonEnd_rate :
    ∃ γ : ℝ, δ⋆ < γ ∧ ∀ (a : Λ) {n : ℕ} (_ : 2 ≤ n) (X : Fin (n + 1) → Label) (d : PolygonDomain n)
      {ends : Fin (n + 1) → C(ChordInterval, Mₛ)}
      (u : Polygon ((selectedGeometry G φ a).polygonData n X d)
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ends) (i : Fin (n + 1))
      (g : HamiltonianChord ((selectedGeometry G φ a).stripDataAtEnd X i)
        (L (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
        (L (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))),
      ends i = g.val →
      ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ T,
            chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
                (u.toFun ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun) (s, t) ∈
              ψ.source ∧
            ‖ψ (chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
                (u.toFun ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
                (u.toFun ∘ (((selectedGeometry G φ a).polygonData n X d).endChart i).toFun))
                closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨γ, hδγ, hγ⟩ := selectedWeight_heightEndRateFacts G φ
  refine ⟨γ, hδγ, ?_⟩
  intro a n hn X d ends u i g hg ψ hψ hzero κ hκ hκγ
  have hA := blockSeedParameterGeometry_matchesEnds (selectedPair G φ) (J₀)
    (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ)
    (Polygon.selectedSeed E) (Polygon.selectedSeed_smooth E) a
  rw [← selectedGeometry_eq] at hA
  have hH : ∀ X Y : Label, ((selectedGeometry G φ a).pairData X Y).hamiltonian =
      (pair₀ X Y).hamiltonian := fun X Y ↦ by
    rw [selectedGeometry_pairData]
    exact selectedPair_hamiltonian G φ X Y
  have hRound : RoundGraphChordGraphNeighborhoods G (selectedGeometry G φ a).pairData := by
    rw [selectedGeometry_pairData]
    exact selectedPair_roundNeighborhoods G φ
  have hB : (selectedGeometry G φ a).stripDataAtEnd X i =
      (selectedGeometry G φ a).pairData (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)
        (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i) := by
    unfold FloerGeometry.stripDataAtEnd
    cases i using Fin.cases <;> rfl
  have hChart : ((selectedGeometry G φ a).polygonData n X d).endChart i =
      ((blockFloerGeometry (selectedPair G φ) (J₀) (Native.Slice.Block.productStructure_compatible
        (Dart E)) (selectedDegree G φ)).polygonData n X d).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  have hLowerUpper (s : ℝ) (hs : (if i = 0 then s ≤ -1 else 1 ≤ s)) :
      u.toFun ((((selectedGeometry G φ a).polygonData n X d).endChart i).toFun (s, 0)) ∈
          (L (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i)) ∧
        u.toFun ((((selectedGeometry G φ a).polygonData n X d).endChart i).toFun (s, 1)) ∈
          L (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i) := by
    have hq : (s, 0) ∈ endHalfStrip (decide (i = 0)) := by
      by_cases hi : i = 0
      · have hs₀ : s ≤ -1 := by simpa [hi] using hs
        exact ⟨by simpa [hi] using hs₀.trans (by norm_num : (-1 : ℝ) ≤ 0), by norm_num⟩
      · have hs₀ : 1 ≤ s := by simpa [hi] using hs
        exact ⟨by simpa [hi] using (zero_le_one.trans hs₀), by norm_num⟩
    have hSides := blockFloerGeometry_chart_boundarySides (selectedPair G φ) (J₀)
      (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ) hn X d i hq
    have hSideLabels := harmonicEnd_sideLabels ((by decide : 1 ≤ 2).trans hn) X i
    rw [hChart, ← hSideLabels.1, ← hSideLabels.2]
    exact ⟨u.onSide _ hSides.1, u.onSide _ hSides.2⟩
  exact roundGraphPolygonEnd_decay_of_rate G φ (selectedGeometry G φ a) hA hH hRound X d u i hγ
    _ _ hB g hg (fun s hs ↦ (hLowerUpper s hs).1) (fun s hs ↦ (hLowerUpper s hs).2) ψ hψ hzero
    κ hκ hκγ

/-- **Domain transport preserves end maps**: on the end half-strip of the reference domain, the
transported map `w ∘ τ_p` of a map `w` on the moving domain `(Src).domain p` reads exactly the end
map of `w` (`blockFloerGeometry_harmonicSourceTransport_end`); hence the straightened end maps, and
the bounds of `exists_selectedPolygonEnd_rate`, coincide. -/
theorem selectedEnd_transport_eq (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) (i : Fin (n + 1)) (f : ℂ → Mₛ)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
        ((f ∘ (harmonicNormalizedSource hn d₀).discTransport p) ∘
          (((selectedGeometry G φ a).polygonData n X d₀.val).endChart i).toFun) q =
      chordFlowRawEnd ((selectedGeometry G φ a).stripDataAtEnd X i)
        (f ∘ (((selectedGeometry G φ a).polygonData n X
          ((harmonicNormalizedSource hn d₀).domain p)).endChart i).toFun) q := by
  have hChart : ∀ d : PolygonDomain n, ((selectedGeometry G φ a).polygonData n X d).endChart i =
      ((blockFloerGeometry (selectedPair G φ) (J₀) (Native.Slice.Block.productStructure_compatible
        (Dart E)) (selectedDegree G φ)).polygonData n X d).endChart i := fun d ↦ by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  unfold chordFlowRawEnd
  rw [hChart, hChart]
  simp only [Function.comp_apply]
  rw [blockFloerGeometry_harmonicSourceTransport_end (selectedPair G φ) (J₀)
    (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ) X hn d₀ p i hq]

end JainFirst.Unconditional.Polygon.Recover
