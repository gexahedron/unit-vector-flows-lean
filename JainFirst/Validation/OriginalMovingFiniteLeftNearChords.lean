module

public import JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor
public import JainFirst.Validation.OriginalMovingLeftExteriorCompletion
public import JainFirst.Validation.OriginalMovingExhaustedBandPassage
public import JainFirst.Validation.OriginalMovingUnpuncturedZeroChord
import Mathlib.Tactic.Linarith

/-!
# Negative-only original finite-neck full-chord near-set supplier

PRIVATE SOURCE ONLY. Compiler and both literal standard-three axiom guards are UNRUN.
Public source pin: 6f647a75.

This extracts only the original left arithmetic and the negative branch of
OriginalMovingFiniteSignedNearChords, source SHA256
12881b1f251ddea9ec4bc02d0bd030d4226728f3dbc7351e02dd9550b8cdfaa4.
The arithmetic lemma is verbatim. The near-set statement specializes only
positive=false; its proof is the verbatim false branch, with indentation
adjusted. There is no right-side theorem or matching consumer in this file.

The same hQ, W, stage, p, b, original pair, c, full translatedData,
lowerTrack, original input/output, T, u, F, F.seq and hEx remain held.
T tends to its actual finite limit; no long-neck hypothesis is inserted.
Every retained centre remains in the distance exclusion. The literal
negative wall is -T, and both full original rail labels are unchanged.

One fixed small-energy eta extracts only an auxiliary bad-window limit.
Original exhaustion at every fixed offset makes that same limit have
zero energy. Its completed full chord is used only for the bad-slice
contradiction; the main F.seq is unchanged. There is no no-loss,
profile admission, adjacent matching, index or inverse conclusion.
-/

@[expose] public noncomputable section

namespace JainFirst.Private.OriginalMovingFiniteLeftNearChords

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology


open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper axes Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes Uref Q)
  (W : NativeCylindricalTestWindow hR) (stage : Finset E) (p b : HilbertParameters)
  {direction : Bool}

local notation "R2" => ℝ × ℝ
local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p stage b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB axes direction
local notation "Uret" => (upperBrane edge hR stage).support
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper axes))


local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR WB stage axes Aret direction)
  (Ksecond : Family G φ edge hRef upper hUpper hR WB stage axes Aret (!direction))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB axes direction

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ,(ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))






open JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor
  JainFirst.Private.OriginalMovingLeftExteriorCompletion
  JainFirst.Private.OriginalMovingExhaustedBandPassage
  JainFirst.Private.OriginalMovingExhaustedBadSliceMass
  JainFirst.Private.OriginalMovingUnpuncturedZeroChord

/-- The literal finite left source escapes past -T on the SAME sample,
not by reflecting a right datum or requiring a long neck. -/
theorem finite_left_escape_past_bounded_actual_neck
    (T : ℕ → ℝ) {t : ℝ} (hTLimit : Tendsto T atTop (𝓝 t))
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) Pred N)
    {ν : ℕ → ℕ} (hν : StrictMono ν) {a : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k ↦ |a k-F.all i (ν k)|) atTop atTop)
    (hLeft : ∀ k, a k ≤ 0) :
    Tendsto (fun k ↦ a k+T (F.seq (ν k))) atTop atBot := by
  have hZero := ha (Sum.inl ())
  change Tendsto (fun k ↦ |a k-0|) atTop atTop at hZero
  have hNegA : Tendsto (fun k ↦ -a k) atTop atTop :=
    hZero.congr (fun k ↦ by simp only [sub_zero,abs_of_nonpos (hLeft k)])
  have hBound := (hTLimit.comp (F.mono.comp hν).tendsto_atTop).eventually
    (gt_mem_nhds (lt_add_one t))
  refine tendsto_atBot.2 fun M ↦ ?_
  filter_upwards [hBound,hNegA.eventually (eventually_ge_atTop ((t+1)-M))] with k hk ha'
  change T (F.seq (ν k)) < t+1 at hk
  linarith

/-- The original SAME finite-neck family is uniformly near its actual
complete outer chord set on the negative physical ray, away from EVERY
retained centre. This is exactly the false specialization of the frozen
both-tail supplier, not a reflection of the original equation or rails. -/
theorem actual_finite_left_eventually_uniform_near_complete_outer_chord_set
    (he : edge ∉ stage)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    {t : ℝ} (hTLimit : Tendsto T atTop (𝓝 t))
    {input output : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
      input.val output.val)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) Pred N)
    (hEx : Exhausts (mass u) F) :
    ∀ epsilon > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ s : ℝ,
      s ≤ 0 →
      (∀ i, R ≤ |s-F.all i n|) →
      ∃ x : HamiltonianChord Aret (Lret chordStart) Uret,
        dist (slice (u (F.seq n)) s) x.val < epsilon := by
  intro epsilon hEpsilon
  by_contra hbad
  push Not at hbad
  obtain ⟨ν,hν,hνP⟩ := extraction_forall_of_frequently
    (fun m : ℕ ↦ hbad ((m : ℝ)+1) (by positivity))
  choose a haLeft haFar haBad using hνP
  have ha (i : Unit ⊕ Fin N) :
      Tendsto (fun k ↦ |a k-F.all i (ν k)|) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ (show (k : ℝ) ≤ (k : ℝ)+1 by linarith).trans (haFar k i))
      tendsto_natCast_atTop_atTop
  have hEscape := finite_left_escape_past_bounded_actual_neck T hTLimit F hν ha haLeft
  have hExact₀ := actual_left_exterior_fulltime_exact_endpoint_windows
    hQ W stage p b Kfirst Ksecond bfirst bsecond c
    (fun k ↦ hT (F.seq (ν k))) hEscape
  obtain ⟨eta,hEta,hPassage⟩ :=
    actual_left_exterior_heterogeneous_endpoint_passage hQ W stage p b Kfirst
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) closedStrip Bret :=
    fun _ _ ↦ translatedData_uniform_confinement hQ W Kfirst Ksecond
      bfirst bsecond (hT n) c (u n) _
  obtain ⟨τ,v,hτ,hLim⟩ :=
    original_exhausted_exact_band_has_unpunctured_auxiliary_limit
      u F hEx hν ha hEta hPassage hConf hExact₀
  have hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q, z.1+a (τ n) ∈ exactEndpointLocus
        (datum (T (F.seq (ν (τ n))))) Aret
        (track (T (F.seq (ν (τ n))))) (fun _ ↦ Uret) (Lret chordStart) Uret :=
    fun Q hQ hQS ↦ hτ.tendsto_atTop.eventually (hExact₀ Q hQ hQS)
  have hMass : ∀ r : ℝ,
      Tendsto (fun n ↦ mass (fun n ↦ u (F.seq (ν (τ n)))) n (a (τ n)+r))
        atTop (𝓝 0) := by
    intro r
    simpa only [mass,Function.comp_apply] using
      ((exhausted_original_mass_tendsto_zero_at_fixed_offset u F hEx hν ha r).comp
        hτ.tendsto_atTop)
  have hω : form.IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  obtain ⟨x,-,hx⟩ := same_unpunctured_original_band_is_complete_zero_energy_chord
    hω.isNondegenerate (fun n ↦ u (F.seq (ν (τ n)))) (fun n ↦ a (τ n))
    (isCompact_cylindricalCompactPerturbationRegion edge WB)
    (actual_left_retained_limit_levels_complete hQ W stage p b he)
    hLim hExact hMass
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.1 hx epsilon hEpsilon).exists
  exact (not_lt_of_ge (haBad (τ n) x)) hn

end JainFirst.Private.OriginalMovingFiniteLeftNearChords

/-- info: 'JainFirst.Private.OriginalMovingFiniteLeftNearChords.finite_left_escape_past_bounded_actual_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingFiniteLeftNearChords.finite_left_escape_past_bounded_actual_neck

/-- info: 'JainFirst.Private.OriginalMovingFiniteLeftNearChords.actual_finite_left_eventually_uniform_near_complete_outer_chord_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingFiniteLeftNearChords.actual_finite_left_eventually_uniform_near_complete_outer_chord_set
