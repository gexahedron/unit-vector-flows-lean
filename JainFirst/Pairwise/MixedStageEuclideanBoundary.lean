module

public import JainFirst.Pairwise.MixedStageEndProjectors
public import JainFirst.Pairwise.MixedStageNormalizedEndC1
public import JainFirst.Pairwise.MixedStageSpatialRoundPrincipal
public import JainFirst.Pairwise.MixedStageSpatialTraceSpan
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Pairwise.MixedStageEndProjectors
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.Strip

/-! True intermediate-stage boundary data in compatible complex Euclidean
coordinates: smooth moving projectors, exponentially convergent first jets,
and the exact transverse chord pair inverse interval. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "data" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (data axes) stage
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "edge" d:max => ite (d = true) chordFinish chordStart

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance complexEuclideanRealInnerProduct (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

/-- The actual smooth moving trace planes have certified Euclidean end models.
The normalized chord models are chosen *before* an incident strip is given. -/
theorem exists_mixedStage_uniform_euclidean_boundaryData [Nonempty D] (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (data axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (data axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (Ch axes stage)) :
    ∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage),
      ∃ (c : Bool → StripTransverseModel Fibre)
        (ψ : Bool → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞),
        ∀ (u : Strip (data axes) i o) (T : StripProductTransport (chordFlowStraightenedMap hω u)),
          let straight := chordFlowStraightenedMap hω u
          (∀ d, SphereStripCertifiedTails (stripSphereCoordinate straight d) (T.coords d).matrix) →
          let Jr := (mixedStageSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap
          ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
            (Q : Bool → Bool → Submodule ℝ (H (n + 1))) (M : Bool → Fibre ≃L[ℝ] H (n + 1)),
            let I₁ := AlmostComplexStructure.ofComplexModule (H (n + 1))
            let J₁ := I₁.toLinearMap.toContinuousLinearMap
            let Ω₁ := (StripProductTransport.modelSymplecticForm straight).transport e.toLinearEquiv
            let P₁ := fun b s ↦ (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap
            n + 1 = Fintype.card D ∧ (∀ x, e (Jr x) = J₁ (e x)) ∧
            (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm straight x y) ∧
            (∀ d b, Q d b = ((c d).planes b 0).map (M d).toLinearMap) ∧
            (∀ d, ∃ hq : straight (edge d, stripTransportMidpoint) ∈ (ψ d).source,
              M d = (mixedStageRotationChartEquiv G axes u T (ψ d) (edge d, stripTransportMidpoint) hq).symm.trans e) ∧
            (∀ d x, M d ((c d).principal 0 x) = J₁ (M d x)) ∧
            (∀ x y, (inner ℂ x y).im = Ω₁ x y) ∧ Ω₁.Compatible I₁ ∧
            (∀ b s, Ω₁.IsLagrangian (P₁ b s)) ∧ (∀ d b, Ω₁.IsLagrangian (Q d b)) ∧
            (∀ b, ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection)) ∧
            (∀ d, Disjoint (Q d false) (Q d true)) ∧
            (∀ (d : Bool) (η : ℝ), |η| < ε →
              (stripConstantPrincipal J₁ η (fun b _ ↦ Q d b) 4).IsInvertible) ∧
            ∀ b d, ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
              ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
                ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, γ, hγ, hModel⟩ := exists_mixedStage_uniform_normalizedEndC1 G φ axes hnd hfinite
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  refine ⟨ε, hε, κ, hκ, fun stage i o ↦ ?_⟩
  let chord (d : Bool) := if d then i else o
  choose ψ hψ c hzero hFrame hL₀ hL₁ hCoeff hInv hProfile using fun d ↦ hModel stage (chord d)
  refine ⟨c, ψ, ?_⟩
  intro u T straight hCert Jr
  let n := Fintype.card D - 1
  have hCard : n + 1 = Fintype.card D := by
    have h : 0 < Fintype.card D := Fintype.card_pos
    dsimp only [n]
    omega
  have hDim : finrank ℝ Fibre = 2 * (n + 1) := by
    rw [hCard, Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  let I := mixedStageSpatialReferenceComplex G axes u
  let Ω := StripProductTransport.modelSymplecticForm straight
  have hComp : Ω.Compatible I := mixedStageSpatialReferenceComplex_compatible G axes u
  obtain ⟨e, hEi, hEΩ⟩ := exists_compatible_euclidean_complex_equiv hComp hDim
  let Ω₁ := Ω.transport e.toLinearEquiv
  let I₁ := AlmostComplexStructure.ofComplexModule (H (n + 1))
  let J₁ := I₁.toLinearMap.toContinuousLinearMap
  have hE (v : Fibre) : e (Jr v) = J₁ (e v) := by
    change e (I v) = (AlmostComplexStructure.ofComplexModule (H (n + 1))) (e v)
    rw [AlmostComplexStructure.ofComplexModule_apply]
    exact hEi v
  have hE' (v : Fibre) : e (StripProductTransport.modelStructure (u := straight) v) = J₁ (e v) := by
    rw [← mixedStageSpatialReferenceComplex_matrix G axes u]
    exact hE v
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
  let P₁ (b : Bool) (s : ℝ) := (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap
  have hLag (b : Bool) (s : ℝ) : Ω₁.IsLagrangian (P₁ b s) :=
    (mixedStageSpatialPlanes_isLagrangian G φ axes u T b s).map_transport
  have hProj (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection) := by
    obtain ⟨k, f, hfs, hf⟩ := exists_mixedStageSpatialTraceSpan G φ axes u T b
    have hRank (s : ℝ) : finrank ℝ (P₁ b s) = n + 1 := by
      have h := (hLag b s).two_mul_finrank
      rw [← e.toLinearEquiv.finrank_eq, hDim] at h
      omega
    refine contDiff_starProjection_of_spanning (P₁ b) hRank
      (fun s j ↦ e (f j s)) (fun j ↦ e.contDiff.comp (hfs j)) ?_
    intro s
    change Submodule.span ℝ (range (e ∘ fun j ↦ f j s)) = (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap
    rw [range_comp]
    change Submodule.span ℝ (e.toLinearMap '' range (fun j ↦ f j s)) = _
    rw [← Submodule.map_span, hf s]
  have hEnd (d : Bool) : ∀ t, straight (edge d, t) = (chord d).val chordStart := by
    cases d
    · exact (hProfile false true i u).1
    · exact (hProfile true false o u).1
  have hDecay (d : Bool) : ∃ C > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      stripMap straight (s, t) ∈ (ψ d).source ∧ ‖ψ d (stripMap straight (s, t))‖ +
        ‖fderivWithin ℝ (ψ d ∘ stripMap straight) closedStrip (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
    rw [closedStrip_eq_stripProduct]
    cases d
    · exact (hProfile false true i u).2 κ hκ hκγ
    · exact (hProfile true false o u).2 κ hκ hκγ
  let q (d : Bool) : Square := (edge d, stripTransportMidpoint)
  have hq (d : Bool) : straight (q d) ∈ (ψ d).source :=
    (hEnd d stripTransportMidpoint).symm ▸ hψ d
  let K (d : Bool) := mixedStageRotationChartEquiv G axes u T (ψ d) (q d) (hq d)
  let M (d : Bool) := (K d).symm.trans e
  let Q (d b : Bool) := ((c d).planes b 0).map (M d).toLinearMap
  have hM (d : Bool) (x : Fibre) : M d ((c d).principal 0 x) = J₁ (M d x) := by
    have hn : ψ d (straight (q d)) = 0 :=
      (congrArg (ψ d) (hEnd d stripTransportMidpoint)).trans (hzero d)
    have h := mixedStageRotationChartEquiv_center_intertwines G axes u T (ψ d) (q d) (hq d)
      hn (c d) (hCoeff d) ((K d).symm x)
    change K d (StripProductTransport.modelStructure (u := straight) ((K d).symm x)) =
      (c d).principal 0 (K d ((K d).symm x)) at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have he : (K d).symm ((c d).principal 0 x) =
        StripProductTransport.modelStructure (u := straight) ((K d).symm x) := by
      apply (K d).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, h]
    change e ((K d).symm ((c d).principal 0 x)) = J₁ (e ((K d).symm x))
    rw [he, hE']
  have hRank (d b : Bool) : 2 * finrank ℝ (Q d b) = finrank ℝ (H (n + 1)) := by
    rw [← (Submodule.equivMapOfInjective (M d).toLinearMap (M d).injective ((c d).planes b 0)).finrank_eq,
      ← (M d).toLinearEquiv.finrank_eq]
    cases b
    · exact (c d).lowerLagrangian.two_mul_finrank
    · exact (c d).upperLagrangian.two_mul_finrank
  have hT (b d : Bool) : ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
    let ρ (s : ℝ) := Real.exp (-κ * |s|)
    have habs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ : Tendsto ρ (tail d) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    obtain ⟨C, hC, hD⟩ := hDecay d
    obtain ⟨N, hN, hT⟩ := (exists_mixedStageSpatial_projection_end_C1 G φ axes u T (ψ d) e hCert
      d (hEnd d) (hψ d) (hzero d) (c d) (hL₀ d) (hL₁ d) (hCoeff d) hρ
      (Eventually.of_forall fun s ↦ Real.exp_nonneg (-κ * |s|)) hC hD b (hq d)).estimate
    exact ⟨N, hN.le, hT⟩
  have hQLag (d b : Bool) : Ω₁.IsLagrangian (Q d b) := by
    have hL : Tendsto (fun s ↦ (P₁ b s).starProjection) (tail d) (𝓝 (Q d b).starProjection) := by
      obtain ⟨N, _, hN⟩ := hT b d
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
    · exact isLagrangian_of_starProjection_tendsto Ω₁ (P₁ b) (Q false b) (hRank false b) (ℓ := atBot)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
    · exact isLagrangian_of_starProjection_tendsto Ω₁ (P₁ b) (Q true b) (hRank true b) (ℓ := atTop)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
  refine ⟨n, e, Q, M, hCard, hE, hEΩ, (fun _ _ ↦ rfl), (fun d ↦ ⟨hq d, rfl⟩), hM, hσ₁, hC₁, hLag, hQLag, hProj,
    (fun d ↦ Submodule.disjoint_map (M d).injective (c d).transverse), ?_, hT⟩
  intro d η hη
  have h := stripConstantPrincipal_properties_of_constantFibreEquiv (M d) ((c d).principal 0) J₁
    (hM d) η (c d).planes 4
  have hEq : (fun b s ↦ ((c d).planes b s).map (M d).toLinearMap) = fun b _ ↦ Q d b := by
    funext b s
    rfl
  rw [hEq] at h
  exact h.2.2.mp (hInv d η hη)

end JainFirst.Pairwise
