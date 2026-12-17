module

public import JainFirst.Pairwise.MixedStageStationaryCharts
public import JainFirst.Pairwise.MixedStageEndC1
public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.StripGluingChartBounds
import all JainFirst.Native.StripAnalysis.TransverseModel
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Chord-selected normalized charts and actual C¹ decay for mixed stages

The normalized chart is selected from the actual chord, independent of the
incident strip and end sign. Its exact principal and transverse tangent planes
supply the weighted inverse and the decay there follows from the actual strip.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 165000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Wv" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "J₀" => potentialProductStructure D
local notation "A" axes:max => mixedStageRoundData axes
local notation "C" axes:max stage:max => mixedStageChord G (A axes) stage
local notation "endTail" out:max => ite (out = true) (atBot : Filter ℝ) atTop
local notation "endCoord" out:max => ite (out = true) chordStart chordFinish
local notation "w" u:max => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected height datum's finite chords give one common weight interval
and one common C¹ rate interval, in exact normalized charts with both actual
supports straightened. The same models work at every incident strip. -/
theorem exists_mixedStage_uniform_normalizedEndC1 (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (A axes) (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (A axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (C axes stage)) :
    ∃ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (g : C axes stage),
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (hx : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
        ψ (g.val chordStart) = 0 ∧
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (A axes) 0 1 ⁻¹' edgeStage stage) c.upperPlane ∧
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
        (∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) ∧
        ∀ (out : Bool) (other : C axes stage)
          (u : Strip (A axes) (if out then other else g) (if out then g else other)),
          (∀ t, chordFlowStraightenedMap (hσ).isNondegenerate u (endCoord out, t) = g.val chordStart) ∧
          ∀ κ : ℝ, 0 < κ → κ < γ → ∃ B > (0 : ℝ), ∀ᶠ s in endTail out, ∀ t ∈ Width,
            (w u) (s, t) ∈ ψ.source ∧ ‖ψ ((w u) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ (w u)) S (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
  classical
  obtain ⟨γ, hγ, hC1⟩ := exists_mixedStage_uniform_C1 G φ axes hnd hfinite
  choose ψ hx Q₀ Q₁ hzero hFrame hQ₀ hQ₁ using fun (stage : Finset E) (g : C axes stage) ↦
    exists_normalized_mixedStageChordChart G φ (hnd stage) g
  let model (stage : Finset E) (g : C axes stage) : StripTransverseModel Fibre := by
    obtain ⟨hcompl, hL₀, hL₁, hJ⟩ := mixedStage_normalizedChart_complementaryLagrangians G φ
      (hnd stage) g (ψ stage g) (hx stage g) (hFrame stage g) (hQ₀ stage g) (hQ₁ stage g)
    exact { form := ((hσ).isNondegenerate.symplecticFormAt (g.val chordStart)).transport
              (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv
            complexStructure := mixedStageStationaryStructure G g
            lowerPlane := Q₀ stage g
            upperPlane := Q₁ stage g
            compatible := hJ
            lowerLagrangian := hL₀
            upperLagrangian := hL₁
            transverse := hcompl.disjoint }
  choose radius hRad hInv using fun (stage : Finset E) (g : C axes stage) ↦
    exists_mixedStageChart_smallWeight_principal_isInvertible G φ (hnd stage) g (ψ stage g)
      (hx stage g) (hFrame stage g) (hQ₀ stage g) (hQ₁ stage g)
  let : ∀ stage : Finset E, Finite (C axes stage) := hfinite
  let : ∀ stage : Finset E, Fintype (C axes stage) := fun _ ↦ Fintype.ofFinite _
  let Chords := Σ (stage : Finset E), C axes stage
  let : Fintype Chords := inferInstance
  let r (g : Chords) : ℝ := radius g.1 g.2
  by_cases hn : (Finset.univ : Finset Chords).Nonempty
  · let ε := Finset.univ.inf' hn r
    have hε : 0 < ε := (Finset.lt_inf'_iff hn).2 fun q _ ↦ hRad q.1 q.2
    refine ⟨ε, hε, γ, hγ, fun stage g ↦ ?_⟩
    refine ⟨ψ stage g, hx stage g, model stage g, hzero stage g, hFrame stage g,
      hQ₀ stage g, hQ₁ stage g,
      mixedStage_normalizedChart_structure_zero G g (ψ stage g) (hx stage g) (hzero stage g) (hFrame stage g),
      ?_, ?_⟩
    · intro δ hδ
      exact hInv stage g δ (hδ.trans_le
        (Finset.inf'_le r (Finset.mem_univ (⟨stage, g⟩ : Chords))))
    · intro out other u
      refine ⟨?_, fun κ hκ hκγ ↦ ?_⟩
      · cases out
        · exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u
        · exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u
      obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 stage g out
      obtain ⟨B, hB, hDecay⟩ := hP other u κ hκ hκγ
      have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ 1 (w u) S := by
        rw [← closedStrip_eq_stripProduct]
        exact (chordFlowStraightenedStrip hσ u).smooth.of_le (by simp)
      have hlim : Tendsto (w u) (endTail out ×ˢ 𝓟 Width) (𝓝 (g.val chordStart)) := by
        cases out
        · exact chordFlowStraightened_tendsto_end hσ u false
        · exact chordFlowStraightened_tendsto_end hσ u true
      exact JainFirst.StripGluing.exists_exp_end_bound_changeChart χ (ψ stage g) hχ
        (hx stage g) hχ₀ (hzero stage g) hu hlim hB (fun s ↦ -κ * |s|)
        (hDecay.mono fun _ hs t ht ↦ (hs t ht).2)
  · refine ⟨1, one_pos, γ, hγ, fun stage g ↦ ?_⟩
    exact (hn ⟨⟨stage, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Pairwise
