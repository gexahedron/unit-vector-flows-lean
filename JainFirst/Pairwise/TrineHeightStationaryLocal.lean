module

public import JainFirst.Pairwise.TrineHeightStationaryRegularity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all JainFirst.Pairwise.TrineHeightStationaryRegularity
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Stationary regularity with only local roundness

The almost complex structure may be changed away from the four height chords.
Roundness on open neighbourhoods of those points suffices for the actual
stationary strip charts, their nonlinear residuals and their bounded inverses.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Compactness of the strip-time interval gives an open set of initial points
whose entire height trajectories remain inside a prescribed open set. -/
theorem isOpen_trineChordFlow_neighbourhood (D : StripData trineProductForm)
    {U : Set TrineProduct} (hU : IsOpen U) :
    IsOpen {x | ∀ t ∈ Icc (0 : ℝ) 1, chordFlow D 0 t x ∈ U} := by
  have hF : Continuous (fun p : TrineProduct × ℝ ↦ chordFlow D 0 p.2 p.1) :=
    (chordFlow_contMDiff D ambientForm_nondegenerate).continuous.comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  have hA := hU.preimage hF
  exact isOpen_iff_mem_nhds.2 fun x hx ↦
    isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht ↦ hA.mem_nhds (hx t ht)

/-- A common weight interval is chosen before the almost complex datum.
Every perturbation that keeps the prescribed height and is round near its four
chord points has genuine regular stationary charts at all those weights. -/
theorem exists_trineHeight_uniform_stationaryRegularity_of_locallyRound
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ η > (0 : ℝ), ∀ (D : StripData trineProductForm),
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      (∀ b : Bool × Bool,
        ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : TangentSpace I₃ x,
            D.complexStructure.tangentEndomorphism (t, x) v = triangleProductStructure x v) →
      ∀ δ : ℝ, 0 < δ → δ < η →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Floer.Strip D input output), ¬u.Nonstationary →
          ∃ c : StripSectionChart D input output 4 δ,
            c.SectionRealized D input output (B false) (B true) ∧
            0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
            HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
            (fderiv ℝ c.sectionMap 0).IsInvertible ∧
            (fderiv ℝ c.sectionMap 0).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  obtain ⟨η, hη, hinv⟩ := exists_trineHeight_uniform_smallWeight_principal_isInvertible ε hε hπ
  refine ⟨η, hη, fun D hH hround δ hδ hsmall ↦ ?_⟩
  refine trineHeight_stationaryRegularity_of_charts_at_weight D δ hδ ?_ ?_
  · intro g
    obtain ⟨b, rfl⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective g
    let g := prescribedHeightChord D ε hH b.1 b.2
    obtain ⟨U, hU, hpU, hJU⟩ := hround b
    let W : Set TrineProduct := {x | ∀ t ∈ Icc (0 : ℝ) 1, chordFlow D 0 t x ∈ U}
    have hW : IsOpen W := isOpen_trineChordFlow_neighbourhood D hU
    have hpW : g.val chordStart ∈ W := by
      intro t _
      change chordFlow D 0 t (globalArcEndPoint b.1 b.2) ∈ U
      rw [prescribedHeight_chordFlow D ε hH, trineInterpolatedFlow_endpoint]
      exact hpU
    obtain ⟨χ, hχ, Q₀, Q₁, h0, hframe, hL₀, hL₁⟩ :=
      exists_normalized_prescribedHeightChordChart D ε hH hε hπ g
    let ψ := χ.restrOpen W hW
    have hx : g.val chordStart ∈ ψ.source := ⟨hχ, hpW⟩
    have hF : partialChartFrame ψ (g.val chordStart) hx =
        tangentSpaceCastModel I₃ (g.val chordStart) := by
      refine Eq.trans ?_ hframe
      apply ContinuousLinearEquiv.ext
      funext v
      change (partialChartFrame ψ (g.val chordStart) hx).toContinuousLinearMap v =
        (partialChartFrame χ (g.val chordStart) hχ).toContinuousLinearMap v
      rw [partialChartFrame_toContinuousLinearMap, partialChartFrame_toContinuousLinearMap]
      rfl
    refine ⟨ψ, hx, Q₀, Q₁, h0, hF, (fun x hx ↦ hL₀ hx.1),
      (fun x hx ↦ hL₁ hx.1), ?_⟩
    intro t ht x hx v
    have hxU : chordFlow D 0 t x ∈ U := hx.2 t ht
    let e := chordFlowTangentTransport D ambientForm_nondegenerate x t
    change e.symm (D.complexStructure.tangentEndomorphism (t, chordFlow D 0 t x) (e v)) =
      triangleProductStructure.toEndomorphism x v
    rw [hJU t ht _ hxU]
    have hE (w : TangentSpace I₃ x) : e w = mfderiv I₃ I₃ (chordFlow D 0 t) x w :=
      chordFlowTangentTransport_apply D ambientForm_nondegenerate x t w
    have hcomm : triangleProductStructure (chordFlow D 0 t x) (e v) =
        e (triangleProductStructure x v) := by
      rw [hE, hE]
      exact prescribedHeight_chordFlow_roundStructure D ε hH 0 t x v
    rw [hcomm, e.symm_apply_apply]
  · intro g ψ hx hF Q₀ Q₁ hQ₀ hQ₁
    exact hinv D hH g ψ hx hF hQ₀ hQ₁ δ (by rwa [abs_of_pos hδ])

/-- Every stationary strip for the prescribed height is regular whenever the
structure is round on open neighbourhoods of the four actual chord points.
The neighbourhoods and the datum are literal geometric objects; the conclusion
constructs the completed nonlinear sections and their native realizations. -/
theorem exists_prescribedHeight_stationaryRegularity_of_locallyRound
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hround : ∀ b : Bool × Bool,
      ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : TangentSpace I₃ x,
          D.complexStructure.tangentEndomorphism (t, x) v = triangleProductStructure x v) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Floer.Strip D input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart D input output 4 δ,
          c.SectionRealized D input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  obtain ⟨η, hη, h⟩ := exists_trineHeight_uniform_stationaryRegularity_of_locallyRound ε hε hπ
  exact ⟨η, hη, h D hH hround⟩

end JainFirst.Pairwise.TrineAmbient
