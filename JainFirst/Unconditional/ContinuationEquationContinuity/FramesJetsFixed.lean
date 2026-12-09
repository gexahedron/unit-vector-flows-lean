module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationEquationContinuity.StripJetTranslation
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Native.StripAnalysis.TailChartReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.StripDomain
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual fixed-strip first jets used by compact continuation splices

The ordinary endpoint strip is the only translated exterior strip in a compact
continuation breaking. Nondegeneracy supplies its already-proved final-frame
end jets. The actual chord-flow straightening differs from that final frame by
one fixed Hamiltonian time map. Therefore its raw first derivatives decay at
both ends; the certified literal transport has the same decay by the existing
finite-rotation theorem. The true raw/transport feature jet is consequently
uniformly continuous under translation on the entire closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Module Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.StripAnalysis
open StripJetTranslation (exists_translation_dist_le_of_tails stripMap_tails)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

section Translation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compactified values and vanishing derivative tails imply uniform
translation continuity of the complete first derivative, in operator norm. -/
theorem featureJet_translation_of_derivative_tails
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (hTail : ∀ positive : Bool, ∀ ε > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot),
      ∀ t ∈ Width, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip (s, t)‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖featureJet f (z + (r, 0)) - featureJet f z‖ ≤ ε := by
  intro ε hε
  obtain ⟨hTopVal, hBotVal⟩ := stripMap_tails f
  obtain ⟨ρ₀, hρ₀, hVal⟩ := exists_translation_dist_le_of_tails
    hf.continuousOn hTopVal hBotVal hε
  let g := fderivWithin ℝ (stripMap f) Floer.closedStrip
  have hg : ContinuousOn g Floer.closedStrip :=
    hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip_sections (by simp)
  have hPair (η s s' t : ℝ) (h : ‖g (s, t)‖ ≤ η / 2) (h' : ‖g (s', t)‖ ≤ η / 2) :
      dist (g (s, t)) (g (s', t)) ≤ η := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add h h').trans_eq (add_halves η))
  have hTop : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ s : ℝ, M ≤ s → ∀ s' : ℝ, M ≤ s' →
      ∀ t ∈ Width, dist (g (s, t)) (g (s', t)) ≤ η := by
    intro η hη
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hTail true (η / 2) (half_pos hη))
    exact ⟨M, fun s hs s' hs' t ht ↦ hPair η s s' t (hM s hs t ht) (hM s' hs' t ht)⟩
  have hBot : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ s : ℝ, s ≤ M → ∀ s' : ℝ, s' ≤ M →
      ∀ t ∈ Width, dist (g (s, t)) (g (s', t)) ≤ η := by
    intro η hη
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hTail false (η / 2) (half_pos hη))
    exact ⟨M, fun s hs s' hs' t ht ↦ hPair η s s' t (hM s hs t ht) (hM s' hs' t ht)⟩
  obtain ⟨ρ₁, hρ₁, hDer⟩ := exists_translation_dist_le_of_tails hg hTop hBot hε
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun r hr z hz ↦ ?_⟩
  have hv := hVal r (hr.trans (min_le_left _ _)) z hz
  have hd := hDer r (hr.trans (min_le_right _ _)) z hz
  rw [dist_eq_norm] at hv hd
  exact norm_prod_le_iff.2 ⟨hv, hd⟩

/-- The first-jet norm is bounded by the same tails plus compactness of the
finite middle strip; this is produced rather than imposed on the family. -/
theorem exists_featureJet_bound_of_derivative_tails
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (hTail : ∀ positive : Bool, ∀ ε > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot),
      ∀ t ∈ Width, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip (s, t)‖ ≤ ε) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet f z‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := exists_closedStrip_fderivWithin_bound_of_tails
    (hf.of_le (by simp) : ContDiffOn ℝ 1 (stripMap f) Floer.closedStrip)
    ⟨1, by simpa using hTail false 1 one_pos⟩ ⟨1, by simpa using hTail true 1 one_pos⟩
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  exact ⟨max C B, fun z hz ↦ norm_prod_le_iff.2
    ⟨(hC _ (mem_range_self (stripParameter z.1, chordParameter z.2))).trans (le_max_left _ _),
      (hB z hz).trans (le_max_right _ _)⟩⟩

end Translation

section EndpointStrip

variable {E : Type} [Fintype E]

variable {P : StripData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : C(ChordInterval, (Dart E → UnitSphere))} (C : ChordFlowCoordinates P L₀ L₁ γ V)

/-- The chosen inverse Hamiltonian flow is the actual time map on the width. -/
theorem back_eq_chordFlow {t : ℝ} (ht : t ∈ Width) (y : (Dart E → UnitSphere)) :
    C.back t y = chordFlow P t 0 y := by
  have h := C.back_flow t (chordFlow P t 0 y)
  rw [hamiltonianFlow_eq_chordFlow P C.hamiltonian_flow ht,
    chordFlow_trans P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate, chordFlow_self] at h
  exact h

/-- Straightening is a fixed smooth readout of the final-frame map. -/
theorem straightC_eq_finalFrame (m : C(Square, (Dart E → UnitSphere))) (q : Square) :
    C.straightC m q = chordFlow P 1 0 (chordToFinalMap P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate m q) := by
  change C.back q.2.val (m q) = chordFlow P 1 0 (chordFlow P q.2.val 1 (m q))
  rw [back_eq_chordFlow C q.2.property, chordFlow_trans P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate]

theorem straightC_chord (g : HamiltonianChord P L₀ L₁) (t : ChordInterval) :
    C.back t.val (g.val t) = g.val chordStart := by
  rw [back_eq_chordFlow C t.property, ← chord_eq_flow P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate g t,
    chordFlow_trans P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate, chordFlow_self]

/-- The actual raw straightening of an endpoint strip has an exponential
first-jet profile at either end, obtained from the published end-jet theorem. -/
theorem exists_straightenedEndpoint_rawProfile
    (endD : NondegenerateEnd P L₀ L₁) {x y : HamiltonianChord P L₀ L₁}
    (u : Strip P x y) (out : Bool) :
    ∃ rate > (0 : ℝ), ∀ d : (Dart E), ∃ B > (0 : ℝ),
      ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop), ∀ t ∈ Width,
        DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
          Floer.closedStrip (s, t) ∧
        ‖ofLp (stripMap (C.straightC u.map) (s, t) d : Vec3) -
          ofLp ((if out then y else x).val chordStart d : Vec3)‖ +
        ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
          Floer.closedStrip (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  have := endD.low_boundaryless
  have := endD.high_boundaryless
  have := endD.low_manifold
  have := endD.high_manifold
  let g : HamiltonianChord P L₀ L₁ := if out then y else x
  obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := exists_finalFrameWitness (sphereProductForm_isSymplectic (Dart E)) P endD.low endD.high
    endD.low_support endD.high_support endD.nondegenerate g out
  have hEnd : (if out then y.val else x.val) = g.val := by cases out <;> rfl
  have hJets := (exists_compactContinuation_endJets_of_witness (sphereProductForm_isSymplectic (Dart E))
    endD.low_support endD.high_support endD.nondegenerate.1 endD.nondegenerate.2.1 out
    (s₀ := 0) (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation g hEnd hp hq W).1
  let vMap := chordToFinalMap P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u.map
  have hv : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel (Dart E)) ∞ (stripMap vMap) Floer.closedStrip :=
    chordToFinalMap_smooth P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u.map u.smooth
  have hFace (t : ChordInterval) : u.map (if out then chordStart else chordFinish, t) = g.val t := by
    cases out
    · exact u.atInput t
    · exact u.atOutput t
  have hvFace (t : ChordInterval) : vMap (if out then chordStart else chordFinish, t) = g.val chordFinish := by
    rw [chordToFinalMap_apply, hFace, ← chord_eq_flow_from_final P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate g t,
      chordFlow_trans P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate, chordFlow_self]
  have hSource : ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop), ∀ t ∈ Width,
      stripMap vMap (s, t) ∈ W.ψ.source :=
    eventually_prod_principal_iff.mp
      ((tendsto_stripMap_of_constant_endFace vMap out hvFace).eventually
        (W.ψ.open_source.mem_nhds (hp ▸ W.hx)))
  have hS : Set.prod (univ : Set ℝ) Width = Floer.closedStrip := by
    ext z
    simp [Set.prod, Floer.closedStrip]
  obtain ⟨B₀, hB₀, h₀⟩ := hJets 0
  obtain ⟨B₁, hB₁, h₁⟩ := hJets 1
  let B := B₀ + B₁ + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hProfile : ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop), ∀ t ∈ Width,
      stripMap vMap (s, t) ∈ W.ψ.source ∧
      ‖W.ψ (stripMap vMap (s, t))‖ +
      ‖fderivWithin ℝ (W.ψ ∘ stripMap vMap) Floer.closedStrip (s, t)‖ ≤
        B * Real.exp (-W.rate * |s|) := by
    filter_upwards [hSource, h₀, h₁] with s hs h₀s h₁s t ht
    refine ⟨hs t ht, ?_⟩
    have h0 := h₀s t ht
    have h1 := h₁s t ht
    rw [norm_iteratedFDerivWithin_zero] at h0
    rw [hS, norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip_sections _ ht)] at h1
    change ‖W.ψ (stripMap vMap (s, t))‖ ≤ B₀ * Real.exp (-W.rate * |s|) at h0
    change ‖fderivWithin ℝ (W.ψ ∘ stripMap vMap) Floer.closedStrip (s, t)‖ ≤
      B₁ * Real.exp (-W.rate * |s|) at h1
    have hExp : 0 ≤ Real.exp (-W.rate * |s|) := Real.exp_nonneg _
    dsimp [B]
    nlinarith
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-W.rate * |s|))
      (if out then (atBot : Filter ℝ) else atTop) (𝓝 0) := by
    have h := cobordismFixedBoundary_exponentialMatrixRate_tendsto W.rate_pos (!out)
    cases out <;> simpa using h
  refine ⟨W.rate, W.rate_pos, fun d ↦ ?_⟩
  let χ (v : (Dart E → UnitSphere)) := ofLp (chordFlow P 1 0 v d : Vec3)
  have hFlow : ContMDiff (sphereProductModel (Dart E)) (sphereProductModel (Dart E)) ∞
      (fun v : Dart E → UnitSphere ↦ chordFlow P 1 0 v) :=
    (chordFlow_contMDiff P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate).comp
      ((contMDiff_const (c := ((1 : ℝ), (0 : ℝ)))).prodMk contMDiff_id)
  have hχ : ContMDiff (sphereProductModel (Dart E)) 𝓘(ℝ, Fin 3 → ℝ) ∞ χ :=
    contMDiff_unitSphere_raw.comp
      ((contMDiff_apply (i := d) : ContMDiff (sphereProductModel (Dart E)) (𝓡 2) ∞
        (fun v : Dart E → UnitSphere ↦ v d)).comp hFlow)
  have hχg : χ (g.val chordFinish) = ofLp (g.val chordStart d : Vec3) := by
    have hg : chordFlow P 1 0 (g.val chordFinish) = g.val chordStart := by
      calc
        chordFlow P 1 0 (g.val chordFinish) = C.back chordFinish.val (g.val chordFinish) :=
          (back_eq_chordFlow C chordFinish.property _).symm
        _ = g.val chordStart := straightC_chord C g chordFinish
    exact congrArg (fun v : Dart E → UnitSphere ↦ ofLp (v d : Vec3)) hg
  have hχu : (χ ∘ stripMap vMap) =
      (fun z : Point ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3)) := by
    funext z
    exact congrArg (fun v : (Dart E → UnitSphere) ↦ ofLp (v d : Vec3))
      (straightC_eq_finalFrame C u.map (stripParameter z.1, chordParameter z.2)).symm
  have hχu_apply (z : Point) : χ (stripMap vMap z) =
      ofLp (stripMap (C.straightC u.map) z d : Vec3) := congrFun hχu z
  obtain ⟨B', hB', h⟩ := exists_closedStrip_tail_C1_smoothReadout W.ψ
    (hp ▸ W.hx) (hp ▸ W.hcenter) χ hχ hv hρ hB hProfile
  refine ⟨B', hB', ?_⟩
  simpa only [hχu, hχu_apply, hχg, g] using h

/-- The raw point and the actual certified matrix, in a single finite feature map. -/
def fixedStraightFeatures {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
    (T : StripProductTransport (C.straightC u.map)) : C(Square, (Dart E → Fin 3 → ℝ) × (Dart E → M₃)) :=
  ⟨fun q ↦ ((fun d ↦ ofLp (C.straightC u.map q d : Vec3)), T.matrixMap q), by
    apply Continuous.prodMk
    · apply continuous_pi
      intro d
      have hd : Continuous (fun q : Square ↦ (C.straightC u.map q d : Vec3)) :=
        continuous_subtype_val.comp ((continuous_apply d).comp (C.straightC u.map).continuous)
      exact (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hd
    · exact T.matrixMap.continuous⟩

theorem contDiffOn_fixedStraightFeatures {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
    (T : StripProductTransport (C.straightC u.map)) :
    ContDiffOn ℝ ∞ (stripMap (fixedStraightFeatures C u T)) Floer.closedStrip :=
  (contDiffOn_pi.2 fun d ↦ raw_straightC_coordinate_smooth C u.map u.smooth d).prodMk
    T.matrixMap_smooth

/-- Published endpoint jets and the literal finite-rotation certificate produce
the complete derivative tails of the exact fixed splice features. -/
theorem fixedStraightFeatures_derivative_tails
    (endD : NondegenerateEnd P L₀ L₁) {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
    (T : StripProductTransport (C.straightC u.map))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d)
      (T.coords d).matrix) :
    ∀ positive : Bool, ∀ ε > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      ‖fderivWithin ℝ (stripMap (fixedStraightFeatures C u T)) Floer.closedStrip (s, t)‖ ≤ ε := by
  intro positive ε hε
  obtain ⟨rate, hRate, hRaw⟩ := exists_straightenedEndpoint_rawProfile C endD u (!positive)
  let a : (Dart E → UnitSphere) := (if positive then x else y).val chordStart
  have hRaw' : ∀ d : (Dart E), ∃ B > (0 : ℝ), ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
        Floer.closedStrip (s, t) ∧
      ‖ofLp (stripMap (C.straightC u.map) (s, t) d : Vec3) - ofLp (a d : Vec3)‖ +
      ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
        Floer.closedStrip (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    cases positive <;> simpa [a] using hRaw
  have hFace (t : ChordInterval) :
      C.straightC u.map (if positive = true then chordFinish else chordStart, t) = a := by
    change C.back t.val (u.map (if positive = true then chordFinish else chordStart, t)) = a
    cases positive
    · change C.back t.val (u.map (chordStart, t)) = y.val chordStart
      rw [u.atOutput, straightC_chord]
    · change C.back t.val (u.map (chordFinish, t)) = x.val chordStart
      rw [u.atInput, straightC_chord]
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hRate positive
  have hρ₀ : ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), 0 ≤ Real.exp (-rate * |s|) :=
    Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  obtain ⟨A, -, hRawBound⟩ := exists_closedStrip_tail_C1_pi
    (fun z : Point ↦ fun d : (Dart E) ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
    (fun d ↦ ofLp (a d : Vec3)) hρ₀ hRaw'
  obtain ⟨-, B, -, hMatrix⟩ := T.exists_certified_end_C1 hCert positive hFace hρ hρ₀ hRaw'
  have hsmall : ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), (A + B) * Real.exp (-rate * |s|) < ε := by
    have h := hρ.const_mul (A + B)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 ε hε
  filter_upwards [hRawBound, hMatrix, hsmall] with s hs hM hsmall t ht
  have hR : ‖fderivWithin ℝ
      (fun z : Point ↦ fun d : (Dart E) ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
      Floer.closedStrip (s, t)‖ ≤ A * Real.exp (-rate * |s|) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht).2
  have hT : ‖fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (s, t)‖ ≤
      B * Real.exp (-rate * |s|) := (le_add_of_nonneg_left (norm_nonneg _)).trans (hM t ht)
  have hRs : DifferentiableWithinAt ℝ
      (fun z : Point ↦ fun d : (Dart E) ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
      Floer.closedStrip (s, t) := (hs t ht).1
  have hTs : DifferentiableWithinAt ℝ (stripMap T.matrixMap) Floer.closedStrip (s, t) :=
    (T.matrixMap_smooth.differentiableOn (by simp)) (s, t) ht
  have hD := (hRs.hasFDerivWithinAt.prodMk hTs.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip_sections _ ht)
  change ‖fderivWithin ℝ
    (fun z : Point ↦ ((fun d : (Dart E) ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3)),
      stripMap T.matrixMap z)) Floer.closedStrip (s, t)‖ ≤ ε
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le (by nlinarith [norm_nonneg (fderivWithin ℝ (stripMap T.matrixMap) Floer.closedStrip (s, t))])
    (by nlinarith [norm_nonneg (fderivWithin ℝ
      (fun z : Point ↦ fun d : (Dart E) ↦ ofLp (stripMap (C.straightC u.map) z d : Vec3))
      Floer.closedStrip (s, t))])

/-- Actual endpoint-strip first jets are uniformly continuous under physical
translation. All hypotheses are existing nondegeneracy and certified frames. -/
theorem fixedStraightFeatures_jet_translation
    (endD : NondegenerateEnd P L₀ L₁) {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
    (T : StripProductTransport (C.straightC u.map))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d)
      (T.coords d).matrix) :
    ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖featureJet (fixedStraightFeatures C u T) (z + (r, 0)) -
        featureJet (fixedStraightFeatures C u T) z‖ ≤ ε :=
  featureJet_translation_of_derivative_tails _ (contDiffOn_fixedStraightFeatures C u T)
    (fixedStraightFeatures_derivative_tails C endD u T hCert)

theorem fixedStraightFeatures_jet_bound
    (endD : NondegenerateEnd P L₀ L₁) {x y : HamiltonianChord P L₀ L₁} (u : Strip P x y)
    (T : StripProductTransport (C.straightC u.map))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d)
      (T.coords d).matrix) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (fixedStraightFeatures C u T) z‖ ≤ B :=
  exists_featureJet_bound_of_derivative_tails _ (contDiffOn_fixedStraightFeatures C u T)
    (fixedStraightFeatures_derivative_tails C endD u T hCert)

end EndpointStrip

end JainFirst.Unconditional.ContinuationEquationContinuity
