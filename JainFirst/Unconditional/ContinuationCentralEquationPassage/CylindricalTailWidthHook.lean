module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ChargedEndpointExtraction
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TailSliceWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityNonnegative
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Connect the native width and realization results at the literal
selected cylindrical endpoint. The two analytic inputs refer to the
actual limit in its original real source, before any full strip exists. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness EquationPassage ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Scl" => complexStrip
local notation "ρ" P:max v:max => continuationLimitDensity (ContinuationData.ofStripData P)
  (realRead v)

/-- In the same real source, the horizontal local bound is needed only
on any one positive radius, and sufficiently far into either tail. -/
def NativeLimitHorizontalTail {M : Type} [MetricSpace M] (v : ℂ → M) : Prop :=
  ∃ (R B r : ℝ), 0 ≤ B ∧ 0 < r ∧
    ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ r → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (realRead v (a,t)) (realRead v (s,t)) ≤ B * |a-s|

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {v : ℂ → M}

/-- The exact vertical slice width is controlled by one integral of the
unchanged original endpoint density, rather than a separate energy. -/
def NativeLimitTransverseSliceCoercivity (P : StripData form) (v : ℂ → M) : Prop :=
  ∃ (R C : ℝ), 0 < C ∧ ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
    dist (realRead v (s,t)) (realRead v (s,0)) ^ 2 ≤
      C * (∫ τ in Icc (0 : ℝ) 1, (ρ P v) (s,τ))

/-- The actual endpoint equation gives a nonnegative original density
on the interior strip, including when that density is read as length-independent continuation data. -/
theorem native_escaping_limit_density_nonneg
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt P v q) {q : R2} (hq : q ∈ Floer.openStrip) :
    0 ≤ (ρ P v) q := by
  apply limiting_continuation_density_nonneg_of_equation
  have hh := hEq q hq
  unfold FloerEquationAt at hh
  simpa only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,ContMDiffMap.coeFn_mk] using hh

/-- On the exact closed strip the original density is a.e. nonnegative;
the two edges are null, irrespective of how the map extends beyond them. -/
theorem native_escaping_limit_density_ae_nonneg
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt P v q) :
    0 ≤ᵐ[volume.restrict Floer.closedStrip] (ρ P v) := by
  have hS : MeasurableSet (Floer.closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  apply (ae_restrict_iff' hS).2
  filter_upwards [Extraction.SmallEnergy.closedStrip_ae_le_openStrip (S := Floer.closedStrip) Subset.rfl]
    with q hq hqS
  exact native_escaping_limit_density_nonneg hEq (hq hqS)

/-- The nonnegative slice integral uses the interior equation; loss of
the two endpoints from that integral does not require boundary smoothness
of an arbitrary outside extension of the limit. -/
theorem native_escaping_limit_slice_energy_nonneg
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt P v q) (s : ℝ) :
    0 ≤ ∫ t in Icc (0 : ℝ) 1, (ρ P v) (s,t) := by
  rw [integral_Icc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo (fun t ht ↦
    native_escaping_limit_density_nonneg hEq (show (s,t) ∈ Floer.openStrip from ht))

/-- Fubini, positivity and the two exact real-source estimates yield the
width condition on the original complex slices, with the same limit and
no gauge change or full-strip hypothesis. -/
theorem native_escaping_limit_tail_width
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt P v q)
    (hEnergy : IntegrableOn (ρ P v) Floer.closedStrip)
    (hHorizontal : NativeLimitHorizontalTail v)
    (hVertical : NativeLimitTransverseSliceCoercivity P v) :
    AutonomousTailSliceWidth v := by
  obtain ⟨R₀,B,r,hB,hr,hH⟩ := hHorizontal
  obtain ⟨R₁,C,hC,hV⟩ := hVertical
  let R := max R₀ R₁
  have h := tail_slice_width_of_slice_energy_radius (u := realRead v)
    (transverse_slice_energy_integrable hEnergy) (native_escaping_limit_slice_energy_nonneg hEq)
    hC hB hr (R₀ := R)
    (fun s a hs ↦ hH s a ((le_max_left _ _).trans hs))
    (fun s hs ↦ hV s ((le_max_right _ _).trans hs))
  intro ε hε
  obtain ⟨R',hR'⟩ := h ε hε
  refine ⟨R',fun s hs t ht ↦ ?_⟩
  simpa only [realRead,comp_apply,equivRealProdCLM_symm_eq_stripPoint,zero_smul,add_zero] using
    hR' s hs t ht

/-- A callback about just the actual unpunctured limit data, before
the analytical tail control is combined with strip realization. -/
def NativeLimitTailAnalysis (P : StripData form) (L₀ L₁ K : Set M)
    (q : (ℂ → M) → Prop) : Prop :=
  ∀ v : ℂ → M, ContMDiffOn Iℂ I ∞ v Scl → MapsTo v Scl K →
    (∀ z ∈ Scl, z.im = 0 → v z ∈ L₀) →
    (∀ z ∈ Scl, z.im = 1 → v z ∈ L₁) →
    (∀ z ∈ Floer.openStrip, FloerEquationAt P v z) →
    IntegrableOn (ρ P v) Floer.closedStrip → q v

/-- The original samples and exact end windows may be retained by the
analytic callback. In particular the horizontal bound need not be provided
for maps which are not the chosen native limit of these samples. -/
def NativeLimitTailSequenceAnalysis (P : StripData form) (L₀ L₁ K : Set M)
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (u : ℕ → ContinuationStrip D lower upper input output)
    (q : (ℂ → M) → Prop) : Prop :=
  ∀ (σ : ℕ → ℕ) (a : ℕ → ℝ) (v : ℂ → M), StrictMono σ →
    (∀ W : Set R2, IsCompact W → W ⊆ Floer.closedStrip → ∀ᶠ n in atTop, ∀ z ∈ W,
      z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁) →
    NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u (σ n)) (a n)) ∅ v →
    IntegrableOn (ρ P v) Floer.closedStrip → q v

end Native

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB

/-- Realize a supplied original cylindrical limit once its two actual
estimates have been verified. This per-limit version needs no uniform
callback extending to maps other than the one extracted. -/
theorem retained_cylindrical_limit_realization_of_slice_bounds
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool) {v : ℂ → Target}
    (hv : ContMDiffOn Iℂ Iret ∞ v Scl) (hvK : MapsTo v Scl Bret)
    (hv₀ : ∀ z ∈ Scl, z.im = 0 → v z ∈ Lret (if positive then chordFinish else chordStart))
    (hv₁ : ∀ z ∈ Scl, z.im = 1 → v z ∈ (upperBrane edge hR s).support)
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt Aret v q)
    (hEn : IntegrableOn (ρ Aret v) Floer.closedStrip)
    (hHorizontal : NativeLimitHorizontalTail v)
    (hVertical : NativeLimitTransverseSliceCoercivity Aret v) :
    ∃ (i o : HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support) (u : Strip Aret i o),
      EqOn u.complexMap v Scl ∧ u.energy = ∫ q in Floer.closedStrip, (ρ Aret v) q := by
  have hWidth := native_escaping_limit_tail_width hEq hEn hHorizontal hVertical
  obtain ⟨i,o,u,hu,_,_,hE,_,_⟩ :=
    retained_cylindrical_unpunctured_limit_realization_from_data hQ W s p b K he positive
      hv hvK hv₀ hv₁ hEq hEn hWidth
  exact ⟨i,o,u,hu,hE⟩

/-- Supply the charged-centre extractor's realization interface for both
literal selected end labels. The horizontal and vertical capabilities
are independent; the conclusion concerns the exact retained datum. -/
theorem retained_cylindrical_unpunctured_tail_hook
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool)
    (hHorizontal : NativeLimitTailAnalysis Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret NativeLimitHorizontalTail)
    (hVertical : NativeLimitTailAnalysis Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret (NativeLimitTransverseSliceCoercivity Aret)) :
    NativeUnpuncturedTailRealization Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret := by
  intro v hv hvK hv₀ hv₁ hEq hEn _
  exact retained_cylindrical_limit_realization_of_slice_bounds hQ W s p b K he positive
    hv hvK hv₀ hv₁ hEq hEn
    (hHorizontal v hv hvK hv₀ hv₁ hEq hEn) (hVertical v hv hvK hv₀ hv₁ hEq hEn)

/-- Sequence-aware callback for the charged-centre extractor. A bound
proved from the exact selected windows reaches the full original strip
without being asserted for unrelated finite-energy maps. -/
theorem retained_cylindrical_unpunctured_tail_sequence_hook
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) (upperBrane edge hR s).support}
    {o : HamiltonianChord Aret (Lret chordStart) (upperBrane edge hR s).support}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret
      (fun _ ↦ (upperBrane edge hR s).support) i.val o.val)
    (hHorizontal : NativeLimitTailSequenceAnalysis Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret u NativeLimitHorizontalTail)
    (hVertical : NativeLimitTailAnalysis Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret (NativeLimitTransverseSliceCoercivity Aret)) :
    NativeUnpuncturedTailSequenceRealization Aret (Lret (if positive then chordFinish else chordStart))
      (upperBrane edge hR s).support Bret u := by
  intro σ a v hσ hExact hLim hEn _
  have hH := hHorizontal σ a v hσ hExact hLim hEn
  obtain ⟨hv,hvK,_,hv₀,hv₁,hEq,_⟩ := hLim
  have hEmpty : complexUnpunctured (∅ : Finset R2) = Scl := by simp [complexUnpunctured]
  rw [hEmpty] at hv hvK hv₀ hv₁
  have hE (q : R2) (hq : q ∈ Floer.openStrip) : FloerEquationAt Aret v q := hEq q hq (by simp)
  exact retained_cylindrical_limit_realization_of_slice_bounds hQ W s p b K he positive
    hv hvK hv₀ hv₁ hE hEn hH (hVertical v hv hvK hv₀ hv₁ hE hEn)

end RetainedCylinder

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_slice_energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_slice_energy_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_tail_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_tail_width

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_limit_realization_of_slice_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_limit_realization_of_slice_bounds

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_tail_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_tail_hook

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_density_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_density_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_density_ae_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_density_ae_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_tail_sequence_hook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_tail_sequence_hook
