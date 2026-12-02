module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryData
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Actual Euclidean boundary data in prescribed chord charts

The existing spatial construction provides compatible Euclidean coordinates and
smooth moving boundary projections. Here the limiting planes are retained as
the exact inverse images of prescribed geometric chord planes. This permits two
strips to use the same physical end charts without transporting any first-jet
estimate through a later axial gauge.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X:max => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "edge" d:max => ite (d = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- In prescribed actual chord charts, the Euclidean limiting planes retain
both their exact geometric formula and all hypotheses of the moving-plane
integer index theorem. -/
theorem exists_roundGraphSpatial_euclideanBoundaryData_in_charts [Nonempty D]
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
    (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label)
    (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
    (u : Strip (pair X Y) input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
    (hCert : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
      (T.coords d).matrix)
    {n : ℕ} (hn : n + 1 = Fintype.card D)
    (ψ : Bool → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    (c : Bool → StripTransverseModel Fibre) (a : Bool → P)
    (ha : ∀ d t, heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
      (edge d, t) = a d)
    (haψ : ∀ d, a d ∈ (ψ d).source) (ha₀ : ∀ d, ψ d (a d) = 0)
    (h₀ : ∀ d, (ψ d).toOpenPartialHomeomorph.IsImage (L X) (c d).lowerPlane)
    (h₁ : ∀ d, (ψ d).toOpenPartialHomeomorph.IsImage
      (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) (c d).upperPlane)
    (hc : ∀ d, (potentialProductStructure D).chartPushforward
      (ψ d).toOpenPartialHomeomorph 0 = (c d).principal 0)
    {ε κ : ℝ} (hκ : 0 < κ)
    (hInv : ∀ d η, |η| < ε →
      (stripConstantPrincipal ((c d).principal 0) η (c d).planes 4).IsInvertible)
    (hProfile : ∀ d, ∃ C > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) (s,t) ∈ (ψ d).source ∧
      ‖ψ d (stripMap (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) (s,t))‖ +
      ‖fderivWithin ℝ (ψ d ∘ stripMap (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
        closedStrip (s,t)‖ ≤ C * Real.exp (-κ * |s|)) :
    let u₀ := HeightGraphStripMap.ofStrip G X Y u
    let w := heightGraphStripStraightenedMap G X Y φ u₀
    ∃ (e : Fibre ≃L[ℝ] H (n + 1))
      (hq : ∀ d, w (edge d, stripTransportMidpoint) ∈ (ψ d).source)
      (Q : Bool → Bool → Submodule ℝ (H (n + 1))),
      let Ω := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
      let P₁ := fun b s ↦ (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
      (∀ x, e (StripProductTransport.modelStructure (u := w) x) = stripEuclideanPrincipal (n + 1) (e x)) ∧
      (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w x y) ∧
      (∀ d b, Q d b = roundGraphSpatialLimitPlaneIn G φ u₀ T e (ψ d)
        (edge d, stripTransportMidpoint) (hq d) (c d) b) ∧
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧
      Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))) ∧
      (∀ b s, Ω.IsLagrangian (P₁ b s)) ∧ (∀ d b, Ω.IsLagrangian (Q d b)) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection)) ∧
      (∀ d, Disjoint (Q d false) (Q d true)) ∧
      (∀ (d : Bool) (η : ℝ), |η| < ε →
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible) ∧
      ∀ b d, ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
        ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
          ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
  intro u₀ w
  obtain ⟨_, _, hData⟩ := exists_roundGraphRelativePair_uniform_spatialBoundaryData_euclidean G φ
  obtain ⟨m, e, _, _, _, _, hm, hE, hEω, _, _, hσ, hComp, hLag, _, hProj, _, _, _⟩ :=
    hData pair hH hRound X Y input output u T hCert
  have hmn : m = n := by omega
  subst m
  let q (d : Bool) := (edge d, stripTransportMidpoint)
  have hq (d : Bool) : w (q d) ∈ (ψ d).source := (ha d stripTransportMidpoint).symm ▸ haψ d
  let K (d : Bool) := roundGraphRotationChartEquiv G φ u₀ T (ψ d) (q d) (hq d)
  let A (d : Bool) := (K d).symm.trans e
  let Q (d b : Bool) := roundGraphSpatialLimitPlaneIn G φ u₀ T e (ψ d) (q d) (hq d) (c d) b
  let P₁ (b : Bool) (s : ℝ) := (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
  let Ω := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
  have hQ (d b : Bool) : Q d b = ((c d).planes b 0).map (A d).toLinearMap := rfl
  have hC1 : ∀ b d, ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ N * Real.exp (-κ * |s|) := by
    intro b d
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    obtain ⟨C, hC, hProfileC⟩ := hProfile d
    obtain ⟨N, hN, hEst⟩ :=
      (exists_roundGraphSpatial_projection_end_C1 G φ u₀ T e (ψ d) hCert d (ha d) (haψ d)
        (ha₀ d) (c d) (h₀ d) (h₁ d) (hc d) hρ
        (Eventually.of_forall fun s ↦ Real.exp_nonneg (-κ * |s|)) hC hProfileC b (hq d)).estimate
    exact ⟨N, hN.le, hEst⟩
  have hRank (d b : Bool) : 2 * finrank ℝ (Q d b) = finrank ℝ (H (n + 1)) := by
    rw [hQ]
    have hr := (Submodule.equivMapOfInjective (A d).toLinearMap (A d).injective ((c d).planes b 0)).finrank_eq
    rw [← hr, ← (A d).toLinearEquiv.finrank_eq]
    cases b
    · exact (c d).lowerLagrangian.two_mul_finrank
    · exact (c d).upperLagrangian.two_mul_finrank
  have hQLag (d b : Bool) : Ω.IsLagrangian (Q d b) := by
    have hL : Tendsto (fun s ↦ (P₁ b s).starProjection) (tail d) (𝓝 (Q d b).starProjection) := by
      obtain ⟨N, _, hN⟩ := hC1 b d
      have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
        cases d
        · exact tendsto_abs_atBot_atTop
        · exact tendsto_abs_atTop_atTop
      have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
      rw [mul_zero] at hρ
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [hN, hρ.eventually (Iio_mem_nhds hη)] with s h₁ h₂
      rw [dist_eq_norm]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁).trans_lt h₂
    cases d
    · exact isLagrangian_of_starProjection_tendsto Ω (P₁ b) (Q false b) (hRank false b) (ℓ := atBot)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
    · exact isLagrangian_of_starProjection_tendsto Ω (P₁ b) (Q true b) (hRank true b) (ℓ := atTop)
        (Eventually.of_forall fun s ↦ hLag b s) (by simpa using hL)
  have hA (d : Bool) (x : Fibre) :
      A d ((c d).principal 0 x) = stripEuclideanPrincipal (n + 1) (A d x) := by
    have hzero : ψ d (w (q d)) = 0 := by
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
    change e ((K d).symm ((c d).principal 0 x)) = stripEuclideanPrincipal (n + 1) (e ((K d).symm x))
    rw [he, hE]
  refine ⟨e, hq, Q, hE, hEω, fun _ _ ↦ rfl, hσ, hComp, hLag, hQLag, hProj, ?_, ?_, hC1⟩
  · intro d
    rw [hQ d false, hQ d true]
    exact Submodule.disjoint_map (A d).injective (c d).transverse
  · intro d η hη
    have h := stripConstantPrincipal_properties_of_constantFibreEquiv (A d) ((c d).principal 0)
      (stripEuclideanPrincipal (n + 1)) (hA d) η (c d).planes 4
    have hEq : (fun b s ↦ ((c d).planes b s).map (A d).toLinearMap) = fun b _ ↦ Q d b := by
      funext b s
      exact (hQ d b).symm
    rw [hEq] at h
    exact h.2.2.mp (hInv d η hη)

end JainFirst.Floer.V4
