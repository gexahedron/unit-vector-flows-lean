module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeNormalizedEndC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeNormalizedEndC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Common normalized end charts for actual graph strips

The chart, its differential, both limiting boundary planes and the invertibility
interval are chosen from the chord before a strip is supplied. Every strip with
that chord has its full first-derivative end estimate in this same chart. Thus
comparing two strips does not require comparing two independently chosen chord
models. Matching oriented frames of the two boundary planes remains a separate
condition.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X => V2.decoratedLabels G X
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "Point" => (ℝ × ℝ)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Choose each normalized geometric end model once, from its chord. The same
chart, exact tangent frame and transverse pair work for every actual strip
incident to that chord, with one common open interval of decay rates. -/
theorem exists_roundGraphRelativePair_uniform_commonEndC1 :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair),
      ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label)
      (g : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)) (positive : Bool),
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (hx : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
        ψ (g.val chordStart) = 0 ∧
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
        (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
        (∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) ∧
        ∀ (other : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
          (u : Strip (pair X Y) (if positive then g else other) (if positive then other else g)),
          let w := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
          (∀ t, w (side positive, t) = g.val chordStart) ∧
          ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
            stripMap w (s, t) ∈ ψ.source ∧ ‖ψ (stripMap w (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap w) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hModel⟩ := exists_roundGraphHeight_uniform_normalizedEndModels G φ
  refine ⟨ε, hε, fun pair hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  refine ⟨γ, hγ, fun X Y g positive ↦ ?_⟩
  let g₀ : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y) :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [hH X Y] using hv t ht⟩
  obtain ⟨ψ, hx, c, hzero, hFrame, h₀, h₁, hJ₀, hInv⟩ := hModel X Y g₀
  refine ⟨ψ, hx, c, hzero, hFrame, h₀, h₁, hJ₀, hInv, fun other u ↦ ?_⟩
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let w := heightGraphStripStraightenedMap G X Y φ u₀
  have hw : w = chordFlowStraightenedMap (hσ).isNondegenerate u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (pair₀ X Y) (q.2 : ℝ) 0 (u.map q) = chordFlow (pair X Y) (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hw' : w = (chordFlowStraightenedStrip hσ u).map := hw
  have hwEnd : ∀ t, w (side positive, t) = g.val chordStart := by
    intro t
    rw [hw]
    cases positive
    · exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u t
    · exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t
  refine ⟨hwEnd, fun κ hκ hκγ ↦ ?_⟩
  let W := BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
  let S' := Set.prod (univ : Set ℝ) Width
  have hS : S' = S := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  let profile (ℓ : Filter ℝ) (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞)
      (C : ℝ) (v : C(ChordInterval × ChordInterval, P)) : Prop :=
    ∀ᶠ s in ℓ, ∀ t ∈ Width, stripMap v (s, t) ∈ χ.source ∧ ‖χ (stripMap v (s, t))‖ +
      ‖fderivWithin ℝ (χ ∘ stripMap v) S' (s, t)‖ ≤ C * Real.exp (-κ * |s|)
  have hDecay :
      ∃ χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞, g.val chordStart ∈ χ.source ∧ χ (g.val chordStart) = 0 ∧
        ∃ C > (0 : ℝ), profile (tail positive) χ C w := by
    cases positive
    · obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 X Y g true
      obtain ⟨C, hC, hProf⟩ := hP other u κ hκ hκγ
      exact ⟨χ, hχ, hχ₀, C, hC, Eq.mp (congrArg (profile atBot χ C) hw'.symm) hProf⟩
    · obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 X Y g false
      obtain ⟨C, hC, hProf⟩ := hP other u κ hκ hκγ
      exact ⟨χ, hχ, hχ₀, C, hC, Eq.mp (congrArg (profile atTop χ C) hw'.symm) hProf⟩
  obtain ⟨χ, haχ, hχ₀, C, hC, hDecay⟩ := hDecay
  have hsmooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ 1 (stripMap w) S' := by
    rw [hS]
    exact (heightGraphStripStraightenedMap_smooth G X Y φ u₀).of_le (by simp)
  have hProf : ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖χ (stripMap w (s, t))‖ +
      ‖fderivWithin ℝ (χ ∘ stripMap w) S' (s, t)‖ ≤ C * Real.exp (-κ * |s|) :=
    hDecay.mono fun _ h t ht ↦ (h t ht).2
  have hNew := JainFirst.StripGluing.exists_exp_end_bound_changeChart χ ψ haχ hx hχ₀ hzero hsmooth
    (tendsto_stripMap_of_constantEnd positive hwEnd) hC (fun s ↦ -κ * |s|) hProf
  rw [← hS]
  exact hNew

end JainFirst.Floer.V4
