module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCommonEnds
import all JainFirst.Floer.Strip

/-!
# Two common chord models before choosing either strip

This specialization retains one physical chart and one transverse plane pair
at each ordered chord. Every strip between those chords has its first-jet
estimate in exactly these charts.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X:max => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "edge" d:max => ite (d = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual two ordered chords determine common charts and limiting planes
before either incident strip is chosen. -/
theorem exists_roundGraphRelativePair_uniform_commonChordModels :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair),
      ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)),
      let a : Bool → P := fun d ↦ (if d then input else output).val chordStart
      ∃ (ψ : Bool → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (c : Bool → StripTransverseModel Fibre),
        (∀ d, a d ∈ (ψ d).source) ∧ (∀ d, ψ d (a d) = 0) ∧
        (∀ d, (ψ d).toOpenPartialHomeomorph.IsImage (L X) (c d).lowerPlane) ∧
        (∀ d, (ψ d).toOpenPartialHomeomorph.IsImage
          (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) (c d).upperPlane) ∧
        (∀ d, (potentialProductStructure D).chartPushforward
          (ψ d).toOpenPartialHomeomorph 0 = (c d).principal 0) ∧
        (∀ d η, |η| < ε →
          (stripConstantPrincipal ((c d).principal 0) η (c d).planes 4).IsInvertible) ∧
        ∀ u : Strip (pair X Y) input output,
          let w := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
          (∀ d t, w (edge d, t) = a d) ∧
          ∀ d κ, 0 < κ → κ < γ → ∃ C > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Icc (0 : ℝ) 1,
            stripMap w (s,t) ∈ (ψ d).source ∧ ‖ψ d (stripMap w (s,t))‖ +
              ‖fderivWithin ℝ (ψ d ∘ stripMap w) closedStrip (s,t)‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hCommon⟩ := exists_roundGraphRelativePair_uniform_commonEndC1 G φ
  refine ⟨ε, hε, fun pair hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hModels⟩ := hCommon pair hH hRound
  refine ⟨γ, hγ, fun X Y input output ↦ ?_⟩
  intro a
  classical
  choose ψ hx c hzero hFrame h₀ h₁ hc hInv hProfile using
    fun d : Bool ↦ hModels X Y (if d then input else output) d
  refine ⟨ψ, c, hx, hzero, h₀, h₁, hc, hInv, fun u ↦ ?_⟩
  constructor
  · intro d
    cases d
    · exact (hProfile false input u).1
    · exact (hProfile true output u).1
  · intro d
    cases d
    · exact (hProfile false input u).2
    · exact (hProfile true output u).2

end JainFirst.Floer.V4
