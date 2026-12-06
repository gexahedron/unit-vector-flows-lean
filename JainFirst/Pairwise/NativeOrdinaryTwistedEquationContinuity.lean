module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationLiteral
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceConsumerRay

/-!
The actual restored-offset equation is continuously C¹ in the neck
parameter, uniformly on one ball of the fixed twisted Sobolev source.
The same statement restricts to the entire selected finite-carrier
threshold with the exact source gauges of that action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Uniform

variable {Q X Y : Type} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At every parameter in its relative neighbourhood the state map and
its actual Fréchet derivative converge uniformly on the same full ball. -/
def UniformStateC1On (F : Q → X → Y) (N : Set Q) (ρ : ℝ) : Prop :=
  ∀ R₀ ∈ N, ∀ e > (0 : ℝ), ∀ᶠ R in 𝓝[N] R₀,
    ∀ x ∈ ball (0 : X) ρ, dist (F R x) (F R₀ x) < e ∧
      dist (fderiv ℝ (F R) x) (fderiv ℝ (F R₀) x) < e

theorem UniformStateC1On.comp {Q' : Type} [TopologicalSpace Q']
    {F : Q → X → Y} {N : Set Q} {ρ : ℝ} (h : UniformStateC1On F N ρ)
    (g : Q' → Q) (hg : Continuous g) :
    UniformStateC1On (F ∘ g) (g ⁻¹' N) ρ := by
  intro R₀ hR₀ e he
  exact ((hg.continuousWithinAt : ContinuousWithinAt g (g ⁻¹' N) R₀).tendsto_nhdsWithin
    (mapsTo_preimage _ _)).eventually (h (g R₀) hR₀ e he)

/-- The state-zero derivative used by the augmented phase inverse is
continuous in the actual operator norm on the same neighbourhood. -/
theorem UniformStateC1On.continuousOn_fderiv_zero {F : Q → X → Y} {N : Set Q} {ρ : ℝ}
    (h : UniformStateC1On F N ρ) (hρ : 0 < ρ) :
    ContinuousOn (fun R ↦ fderiv ℝ (F R) (0 : X)) N := by
  intro R₀ hR₀
  apply Metric.tendsto_nhds.2
  intro e he
  exact (h R₀ hR₀ e he).mono fun _ he' ↦ (he' 0 (mem_ball_self hρ)).2


end Uniform

section BanachStateDerivative

variable {X Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

private theorem restoredBanachEquation_differentiableAt_state {G H : Z × V → V →L[ℝ] V}
    {U : Set Z} {r : ℝ} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : V) r))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : V) r))
    (p : RestoredBanachParameter X Z V) (x : X)
    (hx : (p,x) ∈ restoredParameterDomain U r) :
    DifferentiableAt ℝ (fun y : X ↦ restoredBanachEquation G H U r
      hG.continuousOn hH.continuousOn (p,y)) x := by
  have hc := (contDiffOn_restoredBanachEquation (X := X) hU hG hH).contDiffAt
    ((isOpen_restoredParameterDomain (X := X) (V := V) hU r).mem_nhds hx)
  exact (hc.differentiableAt (by simp)).comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x).differentiableAt

end BanachStateDerivative

section Pair

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "D" => Dart E
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "B" R:max => W.restored (Subtype.val R) (Subtype.property R)
local notation "Parameters" => RestoredBanachParameter X Jet Fibre

local instance : ProperSpace Jet := by
  let : FiniteDimensional ℝ M₃ := Matrix.finiteDimensional
  let : FiniteDimensional ℝ (D → M₃) := inferInstance
  let : FiniteDimensional ℝ (D → Fin 3 → ℝ) := inferInstance
  let : FiniteDimensional ℝ Features := by
    change FiniteDimensional ℝ (ℝ × ((D → Fin 3 → ℝ) × (D → M₃)))
    infer_instance
  let : FiniteDimensional ℝ Jet := by
    change FiniteDimensional ℝ (Features × (Features × Features))
    infer_instance
  exact FiniteDimensional.proper ℝ Jet

/-- Uniform value and state-derivative continuity of the exact selected
original equation, on a common actual region and without dropping its
nonzero physical residual. -/
theorem exists_uniformC1_pulledRestoredEquation (hW : NeckContinuousFrames W) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set A.neighborhood),
      IsOpen N ∧ (⟨a, A.base_mem⟩ : A.neighborhood) ∈ N ∧
      (∀ R ∈ N, MapsTo (intoLiteral W a A R) (ball 0 ρ) (B R.val).nativeChart.region) ∧
      (∀ R ∈ N, ∀ x ∈ ball (0 : X) ρ, DifferentiableAt ℝ (pulledRestoredEquation W a A R) x) ∧
      UniformStateC1On (pulledRestoredEquation W a A) N ρ := by
  obtain ⟨U, r, hU, hr, hBg, hCylinder⟩ := exists_fixedReferenceCoefficientCylinder φ W a
  let N₀ : Set (NeckRay W) := (fixedReferenceBackground φ W a) ⁻¹' boundedCompositionDomain U
  have hN₀ : IsOpen N₀ :=
    (isOpen_boundedCompositionDomain hU).preimage (continuous_fixedReferenceBackground φ W hW a)
  have haN₀ : a ∈ N₀ := hBg
  have hOffset := continuousOn_literalTwistedOffset φ W a hW (N := N₀) (fun R hR ↦
    (fiberFeatureBackground_mem_domain (V := Fibre) (fixedReferenceBackground φ W a R) hR hr).trans hCylinder)
  let N₁ : Set A.neighborhood := Subtype.val ⁻¹' N₀
  have hN₁ : IsOpen N₁ := hN₀.preimage continuous_subtype_val
  let a' : A.neighborhood := ⟨a, A.base_mem⟩
  have haN₁ : a' ∈ N₁ := haN₀
  let p : A.neighborhood → Parameters := ordinaryRestoredParameter φ W a A
  have hp : ContinuousOn p N₁ := continuousOn_ordinaryRestoredParameter φ W a A hW
    (hOffset.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx))
  let g := fixedReferencePrincipal φ W a
  let f := fixedReferenceResidual φ W a
  have hg := (contDiffOn_fixedReferencePrincipal φ W a).mono hCylinder
  have hf := (contDiffOn_fixedReferenceResidual φ W a).mono hCylinder
  have hh := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r)
    (mem_ball_self hr) hf
  let L : Parameters × X → StripLp (E := Fibre) 4 :=
    restoredBanachEquation g (fiberHadamardFactor f) U r hg.continuousOn hh.continuousOn
  have hP₀ : (p a', 0) ∈ restoredParameterDomain U r := by
    change spatialGluingParameterPair (fixedReferenceBackground φ W a a)
      (gaugedTwistedValue W a A a' 0) ∈ boundedCompositionDomain (U ×ˢ ball (0 : Fibre) r)
    rw [map_zero]
    exact spatialGluingParameterPair_mem_domain hBg (mem_ball_self hr)
  obtain ⟨η, hη, hProd, hMod⟩ :=
    exists_uniform_restoredBanachEquation hU hg hh (p a') hP₀
  obtain ⟨ρ₀, hρ₀, J₀, hJ₀, haJ₀, hRegion⟩ := exists_region_ball_intoLiteral W a A
  let N : Set A.neighborhood := (N₁ ∩ p ⁻¹' ball (p a') η) ∩ J₀
  have hN : IsOpen N := (hp.isOpen_inter_preimage hN₁ isOpen_ball).inter hJ₀
  have haN : a' ∈ N := ⟨⟨haN₁, mem_ball_self hη⟩, haJ₀⟩
  let ρ := min ρ₀ η
  have hρ : 0 < ρ := lt_min hρ₀ hη
  have hState {R : A.neighborhood} (hR : R ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      intoLiteral W a A R x ∈ (B R.val).nativeChart.region :=
    hRegion R hR.2 (ball_subset_closedBall ((ball_subset_ball (min_le_left ρ₀ η)) hx))
  have hStateη {x : X} (hx : x ∈ ball (0 : X) ρ) : x ∈ ball (0 : X) η :=
    ball_subset_ball (min_le_right ρ₀ η) hx
  have hEq {R : A.neighborhood} (hR : R ∈ N) :
      EqOn (pulledRestoredEquation W a A R) (fun x ↦ L (p R, x)) (ball (0 : X) ρ) :=
    fun x hx ↦ ordinaryRestoredEquation_eq_banach φ W a A hU hr hCylinder R x (hState hR hx)
      (hProd ⟨hR.1.2, hStateη hx⟩)
  have hDeriv {R : A.neighborhood} (hR : R ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      fderiv ℝ (pulledRestoredEquation W a A R) x =
        fderiv ℝ (fun x ↦ L (p R, x)) x :=
    ((hEq hR).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq
  have hDifferentiable {R : A.neighborhood} (hR : R ∈ N) {x : X} (hx : x ∈ ball (0 : X) ρ) :
      DifferentiableAt ℝ (pulledRestoredEquation W a A R) x := by
    have hPt : (p R,x) ∈ restoredParameterDomain U r := hProd ⟨hR.1.2, hStateη hx⟩
    have hJoint : DifferentiableAt ℝ (fun y : X ↦ L (p R,y)) x :=
      restoredBanachEquation_differentiableAt_state hU hg hh (p R) x hPt
    exact ((hEq hR).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).differentiableAt_iff.mpr hJoint
  refine ⟨ρ, hρ, N, hN, haN, fun _ hR _ hx ↦ hState hR hx,
    fun _ hR _ hx ↦ hDifferentiable hR hx, ?_⟩
  intro R₀ hR₀ e he
  obtain ⟨k, hk, hClose⟩ := hMod e he
  have hpN : ContinuousOn p N := hp.mono (fun _ h ↦ h.1.1)
  have hpk := Metric.tendsto_nhds.1 (hpN R₀ hR₀) k hk
  filter_upwards [hpk, self_mem_nhdsWithin] with R hRclose hR x hx
  rw [hEq hR hx, hEq hR₀ hx, hDeriv hR hx, hDeriv hR₀ hx]
  exact hClose (p R) hR.1.2 (p R₀) hR₀.1.2 hRclose x (hStateη hx)

end Pair

section AllStages

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}
  (S : AllStageTwistedSourceThreshold G φ hw)
  (b : AllStageBrokenConfigurations G φ P) (a : Ici S.start)

local notation "W" => allStageRetainedFrames G φ hw b
local notation "hW" => allStageRetainedFrames_neckContinuous G φ hw b
local notation "ι" => neckRayInclusion G φ W (S.start_mem b)
local notation "g" => retainedTwistedSourceGauge G φ W hW (ι a)
local notation "gS" => S.weightedGauge b a

/-- The selected common-ray equation is V_R⁻¹ of the original restored
section on U_R of the chosen weighted source gauge. -/
def allStagePulledRestoredEquation (R : (gS).neighborhood)
    (x : StripW1p δ (twistedPlanes W (ι a)) 4) : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 :=
  pulledRestoredEquation W (ι a) g (originalGaugePoint G φ W hW (S.start_mem b) a R) x

theorem allStagePulledRestoredEquation_exact (R : (gS).neighborhood)
    (x : StripW1p δ (twistedPlanes W (ι a)) 4) :
    allStagePulledRestoredEquation S b a R x =
      (literalTargetTwist W (ι R.val)).symm
        (((W).restored R.val.val ((S.start_mem b).trans R.val.property)).nativeChart.sectionMap
          (S.sourceIdentification b a R (literalSourceTwist W (ι a) x))) := by
  unfold allStagePulledRestoredEquation pulledRestoredEquation
  rw [intoLiteral_on_commonRay_apply]
  rfl

/-- The exact zero-state operator for the slice inverse in fixed
coordinates. There is no independent derivative or gauge choice. -/
theorem allStagePulledRestoredEquation_fderiv_zero (R : (gS).neighborhood) :
    fderiv ℝ (allStagePulledRestoredEquation S b a R) 0 =
      (literalTargetTwist W (ι R.val)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ
          ((W).restored R.val.val ((S.start_mem b).trans R.val.property)).nativeChart.sectionMap 0).comp
          (((((gS).gauge R).sourceEquiv δ hw.1.le 4).trans
            (literalSourceTwist W (ι R.val))).toContinuousLinearMap)) := by
  unfold allStagePulledRestoredEquation
  rw [fderiv_pulledRestoredEquation_zero, intoLiteral_on_commonRay]
  rfl

/-- At the zero state the above literal equation reads the complete
original physical offset, through exactly the target twist used for D. -/
theorem allStagePulledRestoredEquation_zero (R : (gS).neighborhood) :
    allStagePulledRestoredEquation S b a R 0 =
      (literalTargetTwist W (ι R.val)).symm
        ((W).restored R.val.val ((S.start_mem b).trans R.val.property)).offset := by
  unfold allStagePulledRestoredEquation
  rw [pulledRestoredEquation_zero]
  rfl


/-- Exact ordinary-stage contract on the complete finite carrier's
original selected weight, genuine frames, real twists, and gauges. -/
theorem exists_uniformC1_allStagePulledRestoredEquation :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set (gS).neighborhood),
      IsOpen N ∧ (⟨a, (gS).base_mem⟩ : (gS).neighborhood) ∈ N ∧
      (∀ R ∈ N, MapsTo
        (fun x ↦ S.sourceIdentification b a R (literalSourceTwist W (ι a) x))
        (ball 0 ρ)
        ((W).restored R.val.val ((S.start_mem b).trans R.val.property)).nativeChart.region) ∧
      (∀ R ∈ N, ∀ x ∈ ball 0 ρ, DifferentiableAt ℝ (allStagePulledRestoredEquation S b a R) x) ∧
      UniformStateC1On (allStagePulledRestoredEquation S b a) N ρ := by
  obtain ⟨ρ, hρ, N, hN, ha, hRegion, hDiff, hContinuity⟩ :=
    exists_uniformC1_pulledRestoredEquation φ W (ι a) g hW
  let incl := originalGaugePoint G φ W hW (S.start_mem b) a
  have hIncl : Continuous incl :=
    ((continuous_neckRayInclusion G φ W (S.start_mem b)).comp continuous_subtype_val).subtype_mk _
  refine ⟨ρ, hρ, incl ⁻¹' N, hN.preimage hIncl, ha, ?_,
    fun R hR x hx ↦ hDiff (incl R) hR x hx, hContinuity.comp incl hIncl⟩
  intro R hR x hx
  have h := hRegion (incl R) hR hx
  rw [intoLiteral_on_commonRay_apply] at h
  exact h

/-- Same contract with an explicitly open neighbourhood on the common
closed ray rather than the gauge subtype. The readout along it is an
actual restriction, including at the first allowable neck. -/
theorem exists_uniformC1_allStagePulledRestoredEquation_on_ray :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set (Ici S.start)), IsOpen N ∧ a ∈ N ∧
      ∃ (hN : N ⊆ (gS).neighborhood),
        (∀ R : N, MapsTo
          (fun x ↦ S.sourceIdentification b a ⟨R.val, hN R.property⟩ (literalSourceTwist W (ι a) x))
          (ball 0 ρ)
          ((W).restored R.val.val ((S.start_mem b).trans R.val.property)).nativeChart.region) ∧
        (∀ R : N, ∀ x ∈ ball 0 ρ, DifferentiableAt ℝ
          (allStagePulledRestoredEquation S b a ⟨R.val, hN R.property⟩) x) ∧
        UniformStateC1On (fun R : N ↦
          allStagePulledRestoredEquation S b a ⟨R.val, hN R.property⟩) univ ρ := by
  obtain ⟨ρ, hρ, N, hN, ha, hRegion, hDiff, hCu⟩ :=
    exists_uniformC1_allStagePulledRestoredEquation S b a
  let J := (Subtype.val : (gS).neighborhood → Ici S.start) '' N
  have hJ : IsOpen J := (gS).isOpen_neighborhood.isOpenMap_subtype_val _ hN
  have haJ : a ∈ J := ⟨⟨a, (gS).base_mem⟩, ha, rfl⟩
  have hsub : J ⊆ (gS).neighborhood := by
    rintro _ ⟨R, _, rfl⟩
    exact R.property
  let j (R : J) : (gS).neighborhood := ⟨R.val, hsub R.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjN (R : J) : j R ∈ N := by
    obtain ⟨q, hq, he⟩ := R.property
    have h : q = j R := Subtype.ext he
    rwa [← h]
  have hpre : j ⁻¹' N = univ := eq_univ_of_forall hjN
  have hCu' := hCu.comp j hj
  rw [hpre] at hCu'
  exact ⟨ρ, hρ, J, hJ, haJ, hsub, fun R ↦ hRegion (j R) (hjN R),
    fun R ↦ hDiff (j R) (hjN R), hCu'⟩

end AllStages

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_uniformC1_allStagePulledRestoredEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_uniformC1_allStagePulledRestoredEquation
