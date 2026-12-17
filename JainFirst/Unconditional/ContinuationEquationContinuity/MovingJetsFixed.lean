module

public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsBound
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFixed
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates

/-!
# Actual endpoint jets for the moving continuation splice

The original zero-Hamiltonian endpoint strip has complete end jets by the
published transverse-brane theorem. Those jets give full ambient derivative
decay, including the planar direction, and the certified sphere transports
give their own matrix derivative decay at the same rates. Hence the literal
ambient-and-transport feature jet is uniformly continuous under physical
translation on the whole closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Module Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.ContinuationWeight
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

section ZeroHEnds

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}

/-- Actual end jets of the same original zero-Hamiltonian ordinary strip,
obtained directly from its transverse Lagrangian branes on either end. -/
theorem exists_zeroHStripEndJets (hω : form.IsSymplectic)
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    (lower upper : BraneData I M)
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ : Set M} (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (htrans : ∀ p q, lower.embedding p = upper.embedding q →
      IsCompl (LinearMap.range (mfderiv lower.model I lower.embedding p).toLinearMap)
        (LinearMap.range (mfderiv upper.model I upper.embedding q).toLinearMap))
    {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y) (out : Bool) :
    ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate := by
  let g : HamiltonianChord P L₀ L₁ := if out then y else x
  obtain ⟨p, hp⟩ : g.val chordStart ∈ lower.support := hL₀.symm ▸ g.property.1
  obtain ⟨q, hq⟩ : g.val chordStart ∈ upper.support := by
    rw [hL₁]
    exact (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH g chordFinish) ▸
      g.property.2.1
  obtain ⟨W⟩ := exists_zeroHEndRateWitness hω P hLag₀ hLag₁ out (hp.trans hq.symm)
    (htrans p q (hp.trans hq.symm))
  have hEnd : (if out then y.val else x.val) = g.val := by cases out <;> rfl
  have hJets := exists_zeroHContinuation_endJets_of_witness hω hH hL₀ hL₁ hLag₀ hLag₁ out
    (s₀ := 0) (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation g hEnd hp hq W
  exact ⟨W.rate, W.rate_pos, hEnd.symm ▸ hJets⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- Extract the complete first-jet profile of any smooth finite-dimensional
ambient readout. The actual end chord is constant because its Hamiltonian is
zero; consequently its full physical derivative is literally zero. -/
theorem zeroHChord_readoutProfile
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (u : ContinuationStrip K lower upper input output)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁) (out : Bool) {rate : ℝ}
    (hJets : ContinuationEndJetsAt u out g.val rate)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ι : M → Z) (hι : ContMDiff I 𝓘(ℝ, Z) ∞ ι) :
    ∃ B > (0 : ℝ), ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop), ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ ι (stripMap u.map z)) S₀ (s, t) ∧
      ‖ι (stripMap u.map (s, t)) - ι (g.val chordStart)‖ +
        ‖fderivWithin ℝ (fun z ↦ ι (stripMap u.map z)) S₀ (s, t)‖ ≤
          B * Real.exp (-rate * |s|) := by
  obtain ⟨B₀, R₀, hB₀, -, h₀⟩ := hJets.1 ι hι 0
  obtain ⟨B₁, R₁, hB₁, -, h₁⟩ := hJets.1 ι hι 1
  have hev (R : ℝ) : ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop),
      (if out then s ≤ -R else R ≤ s) := by
    cases out
    · exact eventually_ge_atTop R
    · exact eventually_le_atBot (-R)
  have hfun : (fun z : Point ↦ ι (stripMap u.map z) - ι (g.val (chordParameter z.2))) =
      (fun z : Point ↦ ι (stripMap u.map z) - ι (g.val chordStart)) := by
    funext z
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH g (chordParameter z.2)]
  refine ⟨B₀ + B₁ + 1, by linarith, ?_⟩
  filter_upwards [hev R₀, hev R₁] with s hs₀ hs₁ t ht
  refine ⟨((hι.comp_contMDiffOn u.smooth).contDiffOn.differentiableOn (by simp)) (s, t) ht, ?_⟩
  have h0 := h₀ s t ht hs₀
  have h1 := h₁ s t ht hs₁
  rw [hfun, norm_iteratedFDerivWithin_zero] at h0
  rw [hfun, norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip_sections _ ht),
    fderivWithin_sub_const] at h1
  nlinarith [Real.exp_nonneg (-rate * |s|)]

end ZeroHEnds

section Moving

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (hH : ∀ t y, P.hamiltonian (t, y) = 0)
  {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
  (T : StripProductTransport (sphereCoordsC u.map))
  (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i)
    (T.coords i).matrix)
  (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
    ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate)

include hH hCert hEnds

/-- The literal full ambient-and-transport feature has vanishing complete
derivative tails. Both the planar derivative and every certified sphere
transport derivative are included in this single operator-norm statement. -/
theorem movingTransportFeatures_derivative_tails :
    ∀ positive : Bool, ∀ ε > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      ‖fderivWithin ℝ (stripMap (movingTransportFeatures u.map T)) S₀ (s, t)‖ ≤ ε := by
  intro positive ε hε
  obtain ⟨rate, hRate, hEnd⟩ := hEnds (!positive)
  let g : HamiltonianChord P L₀ L₁ := if positive then x else y
  have hJets : ContinuationEndJetsAt u.toContinuation (!positive) g.val rate := by
    cases positive <;> simpa [g] using hEnd
  have hAmbient := zeroHChord_readoutProfile hH u.toContinuation g (!positive) hJets
    (cobordismFixedBoundary_fullAmbientInclusion D)
    (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff
  have hAmbient' : ∃ A > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦
        (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap u.map z)) S₀ (s, t) ∧
      ‖(cobordismFixedBoundary_fullAmbientInclusion D) (stripMap u.map (s, t)) -
        (cobordismFixedBoundary_fullAmbientInclusion D) (g.val chordStart)‖ +
        ‖fderivWithin ℝ (fun z ↦
          (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap u.map z)) S₀ (s, t)‖ ≤
          A * Real.exp (-rate * |s|) := by
    cases positive <;> simpa using hAmbient
  obtain ⟨A, hA, hAmb⟩ := hAmbient'
  let a := sphereCoords (g.val chordStart)
  have hRaw (i : Bool ⊕ D) : ∃ B > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ ofLp (stripMap (sphereCoordsC u.map) z i : Vec3))
        S₀ (s, t) ∧
      ‖ofLp (stripMap (sphereCoordsC u.map) (s, t) i : Vec3) - ofLp (a i : Vec3)‖ +
        ‖fderivWithin ℝ (fun z ↦ ofLp (stripMap (sphereCoordsC u.map) z i : Vec3)) S₀ (s, t)‖ ≤
          B * Real.exp (-rate * |s|) := by
    have h := zeroHChord_readoutProfile hH u.toContinuation g (!positive) hJets
      (fun q ↦ sphereProj i ((cobordismFixedBoundary_fullAmbientInclusion D) q))
      ((sphereProj i).contDiff.contMDiff.comp (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff)
    cases positive <;> simpa only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, Function.comp_apply, sphereProj_incl, sphereCoordsC_apply,
      Strip.toContinuation_map, stripMap, a, rawPt] using h
  have hFace (t : ChordInterval) :
      sphereCoordsC u.map (if positive = true then chordFinish else chordStart, t) = a := by
    change sphereCoords (u.map (if positive = true then chordFinish else chordStart, t)) = a
    cases positive
    · change sphereCoords (u.map (chordStart, t)) = sphereCoords (y.val chordStart)
      rw [u.atOutput, JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH y t]
    · change sphereCoords (u.map (chordFinish, t)) = sphereCoords (x.val chordStart)
      rw [u.atInput, JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian P hH x t]
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hRate positive
  have hρ₀ : ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), 0 ≤ Real.exp (-rate * |s|) :=
    Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  obtain ⟨-, B, hB, hMatrix⟩ := T.exists_certified_end_C1 hCert positive hFace hρ hρ₀ hRaw
  have hsmall : ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), (A + B) * Real.exp (-rate * |s|) < ε := by
    have h := hρ.const_mul (A + B)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 ε hε
  filter_upwards [hAmb, hMatrix, hsmall] with s hs hM hsmall t ht
  have hAd : ‖fderivWithin ℝ (fun z ↦
      (cobordismFixedBoundary_fullAmbientInclusion D) (stripMap u.map z)) S₀ (s, t)‖ ≤
      A * Real.exp (-rate * |s|) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht).2
  have hTd : ‖fderivWithin ℝ (stripMap T.matrixMap) S₀ (s, t)‖ ≤
      B * Real.exp (-rate * |s|) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hM t ht)
  have hTs : DifferentiableWithinAt ℝ (stripMap T.matrixMap) S₀ (s, t) :=
    (T.matrixMap_smooth.differentiableOn (by simp)) (s, t) ht
  have hD := ((hs t ht).1.hasFDerivWithinAt.prodMk hTs.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip_sections _ ht)
  change ‖fderivWithin ℝ (fun z ↦
    ((cobordismFixedBoundary_fullAmbientInclusion D) (stripMap u.map z), stripMap T.matrixMap z))
      S₀ (s, t)‖ ≤ ε
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le (by nlinarith [Real.exp_nonneg (-rate * |s|)])
    (by nlinarith [Real.exp_nonneg (-rate * |s|)])

/-- Uniform translation continuity of the full actual moving endpoint jet,
from the published zero-H end jets and the same certified transports. -/
theorem movingTransportFeatures_jet_translation :
    ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ S₀,
      ‖featureJet (movingTransportFeatures u.map T) (z + (r, 0)) -
        featureJet (movingTransportFeatures u.map T) z‖ ≤ ε :=
  featureJet_translation_of_derivative_tails _ (contDiffOn_movingTransportFeatures u.map u.smooth T)
    (movingTransportFeatures_derivative_tails hH u T hCert hEnds)

/-- The same actual endpoint jet is globally bounded. -/
theorem movingTransportFeatures_jet_bound :
    ∃ B, ∀ z ∈ S₀, ‖featureJet (movingTransportFeatures u.map T) z‖ ≤ B :=
  exists_featureJet_bound_of_derivative_tails _ (contDiffOn_movingTransportFeatures u.map u.smooth T)
    (movingTransportFeatures_derivative_tails hH u T hCert hEnds)

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
