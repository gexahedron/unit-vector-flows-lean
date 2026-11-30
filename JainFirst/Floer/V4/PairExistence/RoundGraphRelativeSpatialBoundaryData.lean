module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialProjectorEnds
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRoundPrincipal
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Exact Euclidean coordinates for the physical moving graph planes and both transverse end models. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X:max => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance complexEuclideanRealInnerProduct (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

/-- The same actual moving and limiting graph planes, with their signed inverse
interval and genuine first-jet decay, in compatible Euclidean coordinates. -/
theorem exists_roundGraphRelativePair_uniform_spatialBoundaryData_euclidean [Nonempty D] :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair) (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix),
        let P' := roundGraphSpatialPlanes G φ u₀ T
        let J := StripProductTransport.modelStructure (u := w)
        ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
          (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
          (c : Bool → StripTransverseModel Fibre) (C : Bool → (Fibre ≃L[ℝ] H (n + 1))) (κ : ℝ),
          let I₁ := AlmostComplexStructure.ofComplexModule (H (n + 1))
          let J₁ := I₁.toLinearMap.toContinuousLinearMap
          let Ω₁ := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
          let P₁ := fun b s ↦ (P' b s).map e.toLinearMap
          n + 1 = Fintype.card D ∧ (∀ x, e (J x) = J₁ (e x)) ∧
          (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w x y) ∧
          (∀ d b, Q d b = ((c d).planes b 0).map (C d).toLinearMap) ∧ 0 < κ ∧
          (∀ x y, (inner ℂ x y).im = Ω₁ x y) ∧ Ω₁.Compatible I₁ ∧
          (∀ b s, Ω₁.IsLagrangian (P₁ b s)) ∧ (∀ d b, Ω₁.IsLagrangian (Q d b)) ∧
          (∀ b, ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection)) ∧
          (∀ d, Disjoint (Q d false) (Q d true)) ∧
          (∀ (d : Bool) (η : ℝ), |η| < ε →
            (stripConstantPrincipal J₁ η (fun b _ ↦ Q d b) 4).IsInvertible) ∧
          ∀ b d, ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
            ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
              ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hEnd⟩ := exists_roundGraphRelativePair_uniform_spatialProjectorEnds G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u ↦ ?_⟩
  intro u₀ w T hCert P' J
  let n := Fintype.card D - 1
  have hCard : n + 1 = Fintype.card D := by
    have h : 0 < Fintype.card D := Fintype.card_pos
    dsimp only [n]
    omega
  have hDim : finrank ℝ Fibre = 2 * (n + 1) := by
    rw [hCard, Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  let I := roundGraphSpatialReferenceComplex G φ u₀ T
  let Ω := StripProductTransport.modelSymplecticForm w
  have hComp : Ω.Compatible I := roundGraphSpatialReferenceComplex_compatible G φ u₀ T
  have hJ : I.toLinearMap.toContinuousLinearMap = J := roundGraphSpatialReferenceComplex_matrix G φ u₀ T
  obtain ⟨e, hEi, hEΩ⟩ := exists_compatible_euclidean_complex_equiv hComp hDim
  let Ω₁ := Ω.transport e.toLinearEquiv
  let I₁ := AlmostComplexStructure.ofComplexModule (H (n + 1))
  let J₁ := I₁.toLinearMap.toContinuousLinearMap
  have hE (v : Fibre) : e (J v) = J₁ (e v) := by
    rw [← hJ]
    change e (I v) = (AlmostComplexStructure.ofComplexModule (H (n + 1))) (e v)
    rw [AlmostComplexStructure.ofComplexModule_apply]
    exact hEi v
  have hI₁ : I.transport e.toLinearEquiv = I₁ := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro x
    change (I.transport e.toLinearEquiv) x = I₁ x
    rw [AlmostComplexStructure.transport_apply]
    change e (I (e.symm x)) = (AlmostComplexStructure.ofComplexModule (H (n + 1))) x
    rw [AlmostComplexStructure.ofComplexModule_apply, hEi, e.apply_symm_apply]
  have hC₁ : Ω₁.Compatible I₁ := by
    rw [← hI₁]
    exact hComp.transport e.toLinearEquiv
  have hσ₁ (x y : H (n + 1)) : (inner ℂ x y).im = Ω₁ x y := by
    rw [show Ω₁ x y = Ω (e.symm x) (e.symm y) from SymplecticForm.transport_apply _ _ _ _,
      ← hEΩ, e.apply_symm_apply, e.apply_symm_apply]
  let P₁ (b : Bool) (s : ℝ) := (P' b s).map e.toLinearMap
  have hLag (b : Bool) (s : ℝ) : Ω₁.IsLagrangian (P₁ b s) :=
    (roundGraphSpatialPlanes_isLagrangian G φ u₀ T b s).map_transport
  have hProj (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection) := by
    obtain ⟨k, f, hfs, hf⟩ := exists_roundGraphSpatialTraceSpan G φ u₀ T b
    have hRank (s : ℝ) : finrank ℝ (P₁ b s) = n + 1 := by
      have h := (hLag b s).two_mul_finrank
      rw [← e.toLinearEquiv.finrank_eq, hDim] at h
      omega
    refine contDiff_starProjection_of_spanning (P₁ b) hRank
      (fun s i ↦ e (f i s)) (fun i ↦ e.contDiff.comp (hfs i)) ?_
    intro s
    change Submodule.span ℝ (range (e ∘ fun i ↦ f i s)) = (P' b s).map e.toLinearMap
    rw [range_comp]
    change Submodule.span ℝ (e.toLinearMap '' range (fun i ↦ f i s)) = _
    rw [← Submodule.map_span, hf s]
  obtain ⟨γ, hγ, hEnds⟩ := hEnd pair hH hRound
  obtain ⟨Q, c, C, hQ, hTrans, hQR, hInv, hT⟩ :=
    hEnds X Y input output u T hCert (H (n + 1)) e J₁ hE
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  have hC1 := hT κ hκ hκγ
  have hQLag (d b : Bool) : Ω₁.IsLagrangian (Q d b) := by
    have hL : Tendsto (fun s ↦ (P₁ b s).starProjection) (tail d) (𝓝 (Q d b).starProjection) := by
      obtain ⟨N, _, hN⟩ := hC1 b d
      have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
        cases d
        · exact tendsto_abs_atBot_atTop
        · exact tendsto_abs_atTop_atTop
      have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
      rw [mul_zero] at hρ
      apply Metric.tendsto_nhds.mpr
      intro ε' hε'
      filter_upwards [hN, hρ.eventually (Iio_mem_nhds hε')] with s h₁ h₂
      rw [dist_eq_norm]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁).trans_lt h₂
    cases d
    · exact isLagrangian_of_starProjection_tendsto Ω₁ (P₁ b) (Q false b) (hQR false b) (ℓ := atBot)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
    · exact isLagrangian_of_starProjection_tendsto Ω₁ (P₁ b) (Q true b) (hQR true b) (ℓ := atTop)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
  exact ⟨n, e, Q, c, C, κ, hCard, hE, hEΩ, hQ, hκ, hσ₁, hC₁, hLag, hQLag, hProj, hTrans, hInv, hC1⟩

end JainFirst.Floer.V4

