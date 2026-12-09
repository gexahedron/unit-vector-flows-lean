module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndPreferredChartC1
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowRound
public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionPolygon
public import JainFirst.Floer.V4.PairExistence.RoundGraphNormalizedEndModel
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! Read the profile of the same actual graph polygon end in its prescribed
corner chart, on either sign and up to both original sides. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (A : FloerGeometry (I := sphereProductModel (Dart E))
    (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (hA : A.MatchesEnds)
  (hH : ∀ X Y : Option V2.Label,
    (A.pairData X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G A.pairData)
  {n : ℕ} (X : Fin (n+1) → Option V2.Label) (d : PolygonDomain n)
  {labels : Fin (n+1) → Set (Dart E → UnitSphere)}
  {ends : Fin (n+1) → C(ChordInterval,Dart E → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends) (i : Fin (n+1))

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "L" Y => V2.decoratedLabels G Y
local notation "j" Y => decoratedBraneParam G φ (V2.decoration Y)
local notation "B" => A.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (A.polygonData n X d) i)
local notation "w" => chordFlowRawEnd B (u.toFun ∘ (e))
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "ℓ" => endFilter (decide (i=0))
local notation "T" => Icc (0 : ℝ) 1

private theorem closedStrip_product : Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) = Floer.closedStrip := by
  ext q
  exact ⟨fun hq ↦ hq.2,fun hq ↦ ⟨mem_univ _,hq⟩⟩

private def chord_castPair
    {pair₁ pair₂ : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
    {B₁ B₂ : Set (Dart E → UnitSphere)} (h : pair₁ = pair₂)
    (g : HamiltonianChord pair₁ B₁ B₂) : HamiltonianChord pair₂ B₁ B₂ := h ▸ g

private theorem chord_castPair_val
    {pair₁ pair₂ : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
    {B₁ B₂ : Set (Dart E → UnitSphere)} (h : pair₁ = pair₂)
    (g : HamiltonianChord pair₁ B₁ B₂) : (chord_castPair h g).val = g.val := by
  subst pair₂
  rfl

include hA hH hRound in
/-- The actual chord graph determines the autonomous round equation along the
full width of its original polygon end. -/
theorem eventually_roundGraphPolygonEnd_round_cr_closed (a b : Option V2.Label)
    (hB : (B) = A.pairData a b)
    (g : HamiltonianChord B (L a) (L b)) (hg : ends i = g.val) :
    ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ (T),
      mfderivWithin P Iₛ (w) S (s,t) (0,1) =
        (J₀) ((w) (s,t)) (mfderivWithin P Iₛ (w) S (s,t) (1,0)) := by
  let gA := chord_castPair hB g
  have hga : gA.val = g.val := chord_castPair_val hB g
  have hRoundA : ∃ W : Set (ℝ × (Dart E → UnitSphere)), IsOpen W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t, gA.val (chordParameter t)) ∈ W) ∧
      ∀ p ∈ W, (A.pairData a b).complexStructure.tangentEndomorphism p =
        (J₀).toEndomorphism p.2 := hRound a b gA
  obtain ⟨U,hU,hgraph,hJ⟩ := hRoundA
  have hPaths (t : ChordInterval) : (t.val,ends i t) ∈ U := by
    rw [hg,← hga]
    simpa only [chordParameter_coe] using hgraph t.val t.property
  have hJ' : ∀ p ∈ U, (B).complexStructure.tangentEndomorphism p =
      (J₀).toEndomorphism p.2 := by
    rw [hB]
    exact hJ
  have hVec : chordVectorField B =
      fun _ ↦ (sphereProductForm (Dart E)).hamiltonianVectorField
        (sphereProductHeight (roundGraphHeightAxes G φ a b)) := by
    rw [hB]
    exact roundGraphRelativePair_vectorField G φ A.pairData hH a b
  by_cases hi : i = 0
  · have h := eventually_polygonEndFlow_round_cr_negative_closed A hA X d u i hi
      (roundGraphHeightAxes G φ a b) hVec hU hPaths hJ'
    rw [show (ℓ) = atBot by simp [endFilter,hi],← closedStrip_product]
    exact h
  · have h := eventually_polygonEndFlow_round_cr_closed A hA X d u i hi
      (roundGraphHeightAxes G φ a b) hVec hU hPaths hJ'
    rw [show (ℓ) = atTop by simp [endFilter,hi],← closedStrip_product]
    exact h

include hA hH hRound in
/-- The observed C¹ estimate in the specified simultaneous chart has the
same actual chord, two original side traces and full signed half-strip. -/
theorem exists_roundGraphPolygonEnd_preferredChartC1 (a b : Option V2.Label)
    (hB : (B) = A.pairData a b)
    (g : HamiltonianChord B (L a) (L b)) (hg : ends i = g.val)
    (hLower : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,0)) ∈ L a)
    (hUpper : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,1)) ∈ L b)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0) :
    ∃ γ > 0, ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0,
      ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ (T), (w) (s,t) ∈ ψ.source ∧
        ‖ψ ((w) (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ (w)) S (s,t)‖ ≤ C * Real.exp (-rate * |s|) := by
  have hnd := (decorated_nativeNondegenerate_iff G φ (A.pairData a b)
    (V2.decoration a) (V2.decoration b)).1
    (roundGraphRelativePair_nativeNondegenerate G φ A.pairData hH a b)
  have h₀ : range (j a) = L a := range_decoratedBraneParam G φ (V2.decoration a)
  have h₁ : range (j b) = L b := range_decoratedBraneParam G φ (V2.decoration b)
  rw [← hB] at hnd
  have hc := exists_polygonEndFlow_preferredChartC1 (V := Fibre) A hσ X d u i hA
    (i₀ := j a) (i₁ := j b) (J := J₀) (Native.Slice.Block.productStructure_compatible (Dart E)) hnd
  rw [h₀,h₁] at hc
  have he := eventually_roundGraphPolygonEnd_round_cr_closed G φ A hA hH hRound X d u i a b hB g hg
  rw [← closedStrip_product] at he
  rw [← closedStrip_product]
  exact hc g hg hLower hUpper he ψ hψ hzero

end JainFirst.Floer.V4
