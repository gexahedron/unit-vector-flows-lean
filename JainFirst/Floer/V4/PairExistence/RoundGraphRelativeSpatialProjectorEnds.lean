module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialProjectionEnd
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeNormalizedEndC1
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Actual graph boundary projectors converge to their normalized chord planes and retain the same signed inverse interval. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "L" X => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "tail" d => (ite (d = true) (atTop : Filter ℝ) atBot)
local notation "edge" d => (ite (d = true) chordFinish chordStart)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Both ends of the actual moving trace field preserve the original normalized inverse
interval and converge in the projector first jet. The interval is chosen before any pair. -/
theorem exists_roundGraphRelativePair_uniform_spatialProjectorEnds :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair),
      ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
        (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
        (e : Fibre ≃L[ℝ] W) (J : W →L[ℝ] W),
        (∀ x, e (StripProductTransport.modelStructure (u := w) x) = J (e x)) →
        let P' := fun b s ↦ (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
        ∃ (Q : Bool → Bool → Submodule ℝ W)
          (c : Bool → StripTransverseModel Fibre) (A : Bool → (Fibre ≃L[ℝ] W)),
          (∀ d b, Q d b = ((c d).planes b 0).map (A d).toLinearMap) ∧
          (∀ d, Disjoint (Q d false) (Q d true)) ∧
          (∀ d b, 2 * Module.finrank ℝ (Q d b) = Module.finrank ℝ W) ∧
          (∀ (d : Bool) (η : ℝ), |η| < ε →
            (stripConstantPrincipal J η (fun b _ ↦ Q d b) 4).IsInvertible) ∧
          ∀ κ : ℝ, 0 < κ → κ < γ → ∀ b d, ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail d,
            ‖(P' b s).starProjection - (Q d b).starProjection‖ +
              ‖deriv (fun r ↦ (P' b r).starProjection) s‖ ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hRef⟩ := exists_roundGraphRelativePair_uniform_normalizedEndC1 G φ
  refine ⟨ε, hε, fun pair hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hEnd⟩ := hRef pair hH hRound
  refine ⟨γ, hγ, fun X Y input output u ↦ ?_⟩
  intro u₀ w T hCert W _ _ _ e J hJ P'
  choose ψ haψ c ha₀ ha h₀ h₁ hc hInv hProfile using fun d ↦ hEnd X Y input output u d
  let q (d : Bool) : Square := (edge d, stripTransportMidpoint)
  have hq (d : Bool) : w (q d) ∈ (ψ d).source := by
    change w (edge d, stripTransportMidpoint) ∈ (ψ d).source
    rw [ha d stripTransportMidpoint]
    exact haψ d
  let K (d : Bool) := roundGraphRotationChartEquiv G φ u₀ T (ψ d) (q d) (hq d)
  let A (d : Bool) := (K d).symm.trans e
  let Q (d b : Bool) := ((c d).planes b 0).map (A d).toLinearMap
  have hA (d : Bool) (x : Fibre) : A d ((c d).principal 0 x) = J (A d x) := by
    have hzero : ψ d (w (q d)) = 0 := by
      change ψ d (w (edge d, stripTransportMidpoint)) = 0
      rw [ha d stripTransportMidpoint]
      exact ha₀ d
    have h := roundGraphRotationChartEquiv_center_intertwines G φ u₀ T (ψ d) (q d) (hq d)
      hzero (c d) (hc d) ((K d).symm x)
    change K d (StripProductTransport.modelStructure (u := w) ((K d).symm x)) =
      (c d).principal 0 (K d ((K d).symm x)) at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have he : (K d).symm ((c d).principal 0 x) =
        StripProductTransport.modelStructure (u := w) ((K d).symm x) := by
      apply (K d).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, h]
    change e ((K d).symm ((c d).principal 0 x)) = J (e ((K d).symm x))
    rw [he, hJ]
  refine ⟨Q, c, A, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro d
    exact Submodule.disjoint_map (A d).injective (c d).transverse
  · intro d b
    have hRank := (Submodule.equivMapOfInjective (A d).toLinearMap (A d).injective
      ((c d).planes b 0)).finrank_eq
    change 2 * Module.finrank ℝ (((c d).planes b 0).map (A d).toLinearMap) = Module.finrank ℝ W
    rw [← hRank, ← (A d).toLinearEquiv.finrank_eq]
    cases b
    · exact (c d).lowerLagrangian.two_mul_finrank
    · exact (c d).upperLagrangian.two_mul_finrank
  · intro d η hη
    have h := stripConstantPrincipal_properties_of_constantFibreEquiv (A d) ((c d).principal 0) J
      (hA d) η (c d).planes 4
    have hEq : (fun b s ↦ ((c d).planes b s).map (A d).toLinearMap) = fun b _ ↦ Q d b := by
      funext b s
      rfl
    rw [hEq] at h
    exact h.2.2.mp (hInv d η hη)
  · intro κ hκ hκγ b d
    let ρ (s : ℝ) := Real.exp (-κ * |s|)
    have ha' : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ : Tendsto ρ (tail d) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (ha'.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    obtain ⟨C, hC, hProfileC⟩ := hProfile d κ hκ hκγ
    obtain ⟨B, hB, hBtail⟩ :=
      (exists_roundGraphSpatial_projection_end_C1 G φ u₀ T e (ψ d) hCert d (ha d) (haψ d)
        (ha₀ d) (c d) (h₀ d) (h₁ d) (hc d) hρ
        (Eventually.of_forall fun s ↦ Real.exp_nonneg (-κ * |s|)) hC hProfileC b (hq d)).estimate
    exact ⟨B, hB.le, hBtail⟩

end JainFirst.Floer.V4

