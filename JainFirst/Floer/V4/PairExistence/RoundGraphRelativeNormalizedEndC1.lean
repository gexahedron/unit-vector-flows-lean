module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNormalizedEndModel
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
public import JainFirst.StripGluingChartBounds
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Genuine uniform end profiles in the normalized reference charts

The two fixed height chord models come with simultaneous adapted charts.
The actual relative strip has the same chords and the same reverse flow.
Changing to the prescribed chart preserves the common open interval of
first-jet decay rates.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "W" X => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "L" X => V2.decoratedLabels G X
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype E] in
private theorem tendsto_stripMap_of_constantEnd {w : C(Square, P)} (positive : Bool)
    {a : P} (ha : ∀ t, w (side positive, t) = a) :
    Tendsto (stripMap w) ((tail positive) ×ˢ 𝓟 Width) (𝓝 a) := by
  apply tendsto_def.2
  intro U hU
  obtain ⟨O, hOU, hO, haO⟩ := mem_nhds_iff.mp hU
  have hContain : ({side positive} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ w ⁻¹' O := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    have h : s = side positive := mem_singleton_iff.mp hs
    change w (s, t) ∈ O
    rw [h, ha]
    exact haO
  obtain ⟨U₁, U₂, hU₁, _, hside, hUniv, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hO.preimage w.continuous) hContain
  have hEnd : Tendsto stripParameter (tail positive) (𝓝 (side positive)) := by
    cases positive
    · exact stripParameter_tendsto_atBot
    · exact stripParameter_tendsto_atTop
  apply eventually_prod_principal_iff.2
  filter_upwards [hEnd.eventually (hU₁.mem_nhds (hside (mem_singleton _)))] with s hs
  exact fun t _ ↦ hOU (hProd ⟨hs, hUniv (mem_univ _)⟩)

/-- One common invertibility interval, and one common strip decay rate
interval, apply in the actual normalized charts on both selected ends. -/
theorem exists_roundGraphRelativePair_uniform_normalizedEndC1 :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair),
      ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (positive : Bool),
      let a := (if positive then input else output).val chordStart
      let w := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (_ : a ∈ ψ.source) (c : StripTransverseModel Fibre),
        ψ a = 0 ∧ (∀ t, w (side positive, t) = a) ∧
        ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
        (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
        (∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) ∧
        ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
          stripMap w (s, t) ∈ ψ.source ∧ ‖ψ (stripMap w (s, t))‖ +
          ‖fderivWithin ℝ (ψ ∘ stripMap w) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hModel⟩ := exists_roundGraphHeight_uniform_normalizedEndModels G φ
  refine ⟨ε, hε, fun pair hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  refine ⟨γ, hγ, fun X Y input output u positive ↦ ?_⟩
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let w := heightGraphStripStraightenedMap G X Y φ u₀
  let g := if positive then input else output
  let a := g.val chordStart
  have hw : w = chordFlowStraightenedMap (hσ).isNondegenerate u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (pair₀ X Y) (q.2 : ℝ) 0 (u.map q) = chordFlow (pair X Y) (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hw' : w = (chordFlowStraightenedStrip hσ u).map := hw
  have hwEnd : ∀ t, w (side positive, t) = a := by
    intro t
    rw [hw]
    cases positive
    · exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u t
    · exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t
  let g₀ : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y) :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [hH X Y] using hv t ht⟩
  obtain ⟨ψ, haψ, c, hzero, _, h₀, h₁, hJ₀, hInv⟩ := hModel X Y g₀
  refine ⟨ψ, haψ, c, hzero, hwEnd, h₀, h₁, hJ₀, hInv, fun κ hκ hκγ ↦ ?_⟩
  let S' := Set.prod (univ : Set ℝ) Width
  have hS : S' = S := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  let profile (ℓ : Filter ℝ) (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) P (W X) ∞)
      (C : ℝ) (v : C(Square, P)) : Prop :=
    ∀ᶠ s in ℓ, ∀ t ∈ Width, stripMap v (s, t) ∈ χ.source ∧ ‖χ (stripMap v (s, t))‖ +
      ‖fderivWithin ℝ (χ ∘ stripMap v) S' (s, t)‖ ≤ C * Real.exp (-κ * |s|)
  have hDecay :
      ∃ χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) P (W X) ∞, a ∈ χ.source ∧ χ a = 0 ∧
        ∃ C > (0 : ℝ), profile (tail positive) χ C w := by
    cases positive
    · obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 X Y output true
      obtain ⟨C, hC, hProf⟩ := hP input u κ hκ hκγ
      exact ⟨χ, hχ, hχ₀, C, hC, Eq.mp (congrArg (profile atBot χ C) hw'.symm) hProf⟩
    · obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 X Y input false
      obtain ⟨C, hC, hProf⟩ := hP output u κ hκ hκγ
      exact ⟨χ, hχ, hχ₀, C, hC, Eq.mp (congrArg (profile atTop χ C) hw'.symm) hProf⟩
  obtain ⟨χ, haχ, hχ₀, C, hC, hDecay⟩ := hDecay
  have hsmooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ 1 (stripMap w) S' := by
    rw [hS]
    exact (heightGraphStripStraightenedMap_smooth G X Y φ u₀).of_le (by simp)
  have hProf : ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖χ (stripMap w (s, t))‖ +
      ‖fderivWithin ℝ (χ ∘ stripMap w) S' (s, t)‖ ≤ C * Real.exp (-κ * |s|) :=
    hDecay.mono fun _ h t ht ↦ (h t ht).2
  have hNew := JainFirst.StripGluing.exists_exp_end_bound_changeChart χ ψ haχ haψ hχ₀ hzero hsmooth
    (tendsto_stripMap_of_constantEnd positive hwEnd) hC (fun s ↦ -κ * |s|) hProf
  rw [← (show Set.prod (univ : Set ℝ) Width = S from hS)]
  exact hNew

end JainFirst.Floer.V4

