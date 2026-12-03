module

public import JainFirst.Pairwise.MixedStageRelativeCompatibleCoreProjectorTail
public import JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
public import JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCompactPrincipal
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
import all JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual Euclidean relative-index data for an arbitrary compatible core

The Hamiltonian is fixed and only the finite literal chord neighborhoods
are round. The reference model is measured on the very same curved trace
planes. Its limiting models use common, preselected native chord charts,
with the precise inverse-chart differential retained in the output, so
no unitary matching or relative index relation is presumed.
-/

public noncomputable section

open Complex Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "P" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "σ" => sphereProductForm Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "C" A:max stage:max => mixedStageChord G A stage
local notation "side" b:max => mixedStageRelativeEdge b
local notation "End" b:max => (mixedStageRelativeEdge b, stripTransportMidpoint)
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

local instance mixedStageRelativeCompatibleCoreEuclideanExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The measured actual compatible-core traces admit exact smooth
projectors and certified exponential end jets. The round constant end
inverse interval is the common one from the finite original chord models. -/
theorem exists_mixedStageRelativeCompatibleCoreEuclidean [Nonempty Dt] (axes : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (mixedStageRoundData axes) hω (vertexBraneParam G φ) (nativeStageParam stage)
      (chordFlow (mixedStageRoundData axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (C (mixedStageRoundData axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∃ κ > (0 : ℝ), ∀ (stage : Finset E) (i o : C A stage),
        ∃ (c : Bool → StripTransverseModel Fibre)
          (ψ : Bool → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞),
          ∀ (u : Strip A i o),
            let u₀ := MixedStageCompatibleCoreMap.ofStrip G u
            let U := u₀.straightened axes
            ∀ (T : StripProductTransport U),
              (∀ d, SphereStripCertifiedTails (stripSphereCoordinate U d) (T.coords d).matrix) →
              ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
                (hp : ∀ d : Bool, U (End d) ∈ (ψ d).source),
                let I := AlmostComplexStructure.ofComplexModule (H (n + 1))
                let Ω := (modelSymplecticForm U).transport e.toLinearEquiv
                let P' := fun b s ↦ (mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T b s).map e.toLinearMap
                let Q := fun d b ↦ ((c d).planes b 0).map
                  (mixedStageRelativeEndpointModel G axes u T e d (ψ d) (hp d)).toLinearMap
                n + 1 = Fintype.card Dt ∧
                (∀ x, e (modelStructure (u := U) x) = Complex.I • e x) ∧
                (∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm U x y) ∧
                (∀ x y, (inner ℂ x y).im = Ω x y) ∧ Ω.Compatible I ∧
                (∀ b s, Ω.IsLagrangian (P' b s)) ∧ (∀ d b, Ω.IsLagrangian (Q d b)) ∧
                (∀ b, ContDiff ℝ ∞ (fun s ↦ (P' b s).starProjection)) ∧
                (∀ d, Disjoint (Q d false) (Q d true)) ∧
                (∀ (d : Bool) (η : ℝ), |η| < ε →
                  (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible) ∧
                ∀ b d, ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
                  ‖(P' b s).starProjection - (Q d b).starProjection‖ +
                    ‖deriv (fun r ↦ (P' b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hProfiles⟩ := exists_mixedStageCompatibleCore_uniform_normalizedEndC1 G φ axes hnd hfinite
  refine ⟨ε, hε, fun A hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hProfiles⟩ := hProfiles A hH hRound
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun stage i o ↦ ?_⟩
  let chord (d : Bool) := if d then i else o
  choose ψ hψ c hzero hLower hUpper hCoeff hInv hProfile using fun d ↦ hProfiles stage (chord d)
  refine ⟨c, ψ, ?_⟩
  intro u u₀ U T hCert
  have hw : U = chordFlowStraightenedMap hω u := MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH u
  have hw' : U = (chordFlowStraightenedStrip (sphereProductForm_isSymplectic Dt) u).map := hw
  have hEnd (d : Bool) : ∀ t, U (side d, t) = (chord d).val chordStart := by
    rw [hw]
    cases d
    · exact (hProfile false true i u).1
    · exact (hProfile true false o u).1
  have hDecay (d : Bool) : ∃ B > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      stripMap U (s, t) ∈ (ψ d).source ∧ ‖ψ d (stripMap U (s, t))‖ +
        ‖fderivWithin ℝ (ψ d ∘ stripMap U) closedStrip (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
    rw [hw', closedStrip_eq_stripProduct]
    cases d
    · exact (hProfile false true i u).2 κ hκ hκγ
    · exact (hProfile true false o u).2 κ hκ hκγ
  have hup (d : Bool) : (ψ d).toOpenPartialHomeomorph.IsImage
      (chordFlow (mixedStageRoundData axes) 0 1 ⁻¹' edgeStage stage) (c d).upperPlane := by
    rw [← mixedStageCompatibleCore_chordFlow_eq axes hH]
    exact hUpper d
  let n := Fintype.card Dt - 1
  have hCard : n + 1 = Fintype.card Dt := by
    have h : 0 < Fintype.card Dt := Fintype.card_pos
    dsimp only [n]
    omega
  have hDim : finrank ℝ Fibre = 2 * (n + 1) := by
    rw [hCard, Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  let J := mixedStageCompatibleCoreSpatialReferenceComplex G axes u₀
  let Ω₀ := modelSymplecticForm U
  have hC : Ω₀.Compatible J := mixedStageCompatibleCoreSpatialReferenceComplex_compatible G axes u₀
  obtain ⟨e, he, heΩ⟩ := exists_compatible_euclidean_complex_equiv hC hDim
  have heJ (x : Fibre) : e (modelStructure (u := U) x) = Complex.I • e x := by
    rw [← mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes u₀]
    exact he x
  let Ω := Ω₀.transport e.toLinearEquiv
  let I := AlmostComplexStructure.ofComplexModule (H (n + 1))
  let Je := stripEuclideanPrincipal (n + 1)
  have hI : J.transport e.toLinearEquiv = I := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro x
    change (J.transport e.toLinearEquiv) x = (AlmostComplexStructure.ofComplexModule (H (n + 1))) x
    rw [AlmostComplexStructure.transport_apply, AlmostComplexStructure.ofComplexModule_apply]
    change e (J (e.symm x)) = Complex.I • x
    rw [he, e.apply_symm_apply]
  have hΩC : Ω.Compatible I := by
    rw [← hI]
    exact hC.transport e.toLinearEquiv
  have hΩ (x y : H (n + 1)) : (inner ℂ x y).im = Ω x y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact (heΩ x y).trans (SymplecticForm.transport_apply_apply Ω₀ e.toLinearEquiv x y).symm
  let P' (b : Bool) (s : ℝ) := (mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T b s).map e.toLinearMap
  have hp (d : Bool) : U (End d) ∈ (ψ d).source :=
    (hEnd d stripTransportMidpoint).symm ▸ hψ d
  let K (d : Bool) := (T.tangentFromModel (End d)).trans (partialChartFrame (ψ d) (U (End d)) (hp d))
  let M (d : Bool) := (K d).symm.trans e
  let Q (d b : Bool) := ((c d).planes b 0).map (M d).toLinearMap
  have hLag (b : Bool) (s : ℝ) : Ω.IsLagrangian (P' b s) :=
    (mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ axes u₀ T b s).map_transport
  have hProj (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P' b s).starProjection) := by
    obtain ⟨k, a, haS, haP⟩ := exists_mixedStageCompatibleCoreSpatialTraceSpan G φ axes u₀ T b
    have hRank (s : ℝ) : finrank ℝ (P' b s) = n + 1 := by
      have h := (hLag b s).two_mul_finrank
      rw [← e.toLinearEquiv.finrank_eq, hDim] at h
      omega
    refine contDiff_starProjection_of_spanning (P' b) hRank
      (fun s j ↦ e (a j s)) (fun j ↦ e.contDiff.comp (haS j)) ?_
    intro s
    change Submodule.span ℝ (range (e ∘ fun j ↦ a j s)) = (mixedStageCompatibleCoreSpatialPlanes G φ axes u₀ T b s).map e.toLinearMap
    rw [range_comp]
    change Submodule.span ℝ (e.toLinearMap '' range (fun j ↦ a j s)) = _
    rw [← Submodule.map_span, haP s]
  have hT (b d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P' b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P' b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|) := by
    let ρ (s : ℝ) := Real.exp (-κ * |s|)
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ : Tendsto ρ (tail d) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    obtain ⟨B,hB,hDecay'⟩ := hDecay d
    obtain ⟨N,hN,hn⟩ := (exists_mixedStageRelativeCompatibleCore_projection_end_C1 G φ axes u₀ T
      (ψ d) e hCert d (hEnd d) (hψ d) (hzero d) (c d) (hLower d) (hup d) hρ
      (Eventually.of_forall fun s ↦ Real.exp_nonneg (-κ * |s|)) hB hDecay' b (hp d)).estimate
    exact ⟨N,hN.le,hn⟩
  have hQLag (d b : Bool) : Ω.IsLagrangian (Q d b) := by
    have hRank : 2 * finrank ℝ (Q d b) = finrank ℝ (H (n + 1)) := by
      rw [← (Submodule.equivMapOfInjective (M d).toLinearMap (M d).injective ((c d).planes b 0)).finrank_eq,
        ← (M d).toLinearEquiv.finrank_eq]
      cases b
      · exact (c d).lowerLagrangian.two_mul_finrank
      · exact (c d).upperLagrangian.two_mul_finrank
    have hL : Tendsto (fun s ↦ (P' b s).starProjection) (tail d) (𝓝 (Q d b).starProjection) := by
      obtain ⟨N,_,hN⟩ := hT b d
      have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
        cases d
        · exact tendsto_abs_atBot_atTop
        · exact tendsto_abs_atTop_atTop
      have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
      rw [mul_zero] at hρ
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [hN,hρ.eventually (Iio_mem_nhds hη)] with s h₁ h₂
      rw [dist_eq_norm]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁).trans_lt h₂
    cases d
    · exact isLagrangian_of_starProjection_tendsto Ω (P' b) (Q false b) hRank (ℓ := atBot)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
    · exact isLagrangian_of_starProjection_tendsto Ω (P' b) (Q true b) hRank (ℓ := atTop)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
  refine ⟨n,e,hp,hCard,heJ,heΩ,hΩ,hΩC,hLag,hQLag,hProj,
    fun d ↦ Submodule.disjoint_map (M d).injective (c d).transverse, ?_, hT⟩
  intro d η hη
  have hk (x : Fibre) : K d (modelStructure (u := U) x) = (c d).principal 0 (K d x) := by
    have heq : ψ d (U (End d)) = 0 := (hEnd d stripTransportMidpoint).symm ▸ hzero d
    rw [← hCoeff d, partialChartStructure_center (potentialProductStructure Dt) (ψ d) (hp d) heq]
    change partialChartFrame (ψ d) (U (End d)) (hp d)
      (T.tangentFromModel (End d) (modelStructure (u := U) x)) =
      partialChartFrame (ψ d) (U (End d)) (hp d) ((potentialProductStructure Dt).toEndomorphism (U (End d))
        ((partialChartFrame (ψ d) (U (End d)) (hp d)).symm
          (partialChartFrame (ψ d) (U (End d)) (hp d) (T.tangentFromModel (End d) x))))
    rw [ContinuousLinearEquiv.symm_apply_apply, T.tangentFromModel_intertwines]
  have hM (x : Fibre) : M d ((c d).principal 0 x) = Je (M d x) := by
    have hh := hk ((K d).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    have hEq : (K d).symm ((c d).principal 0 x) = modelStructure (u := U) ((K d).symm x) := by
      apply (K d).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hh]
    change e ((K d).symm ((c d).principal 0 x)) = Je (e ((K d).symm x))
    rw [hEq, heJ]
    exact (AlmostComplexStructure.ofComplexModule_apply _).symm
  have h := stripConstantPrincipal_properties_of_constantFibreEquiv (M d) ((c d).principal 0) Je
    hM η (c d).planes 4
  have hEq : (fun b s ↦ ((c d).planes b s).map (M d).toLinearMap) = fun b _ ↦ Q d b := by
    funext b s
    rfl
  rw [hEq] at h
  exact h.2.2.mp (hInv d η hη)

end JainFirst.Pairwise
