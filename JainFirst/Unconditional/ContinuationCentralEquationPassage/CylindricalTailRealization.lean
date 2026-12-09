module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedEscapingLimits
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ClosedWindowEquation
public import JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! A confined unpunctured limit at the actual retained cylindrical end
realizes an entire native strip. The only remaining analytic input here
is the decay of widths of the far transverse slices. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness EquationPassage ContinuationEndWindowPassage
  Extraction.SmallEnergy CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "Scl" => complexStrip
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-- This condition refers to the same full closed transverse slices of the
actual limit, before either chord or compactification has been selected. -/
def AutonomousTailSliceWidth {M : Type} [MetricSpace M] (v : ℂ → M) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
    dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε

section Readback

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {v : ℂ → M}

private theorem closed_cr_of_zeroHamiltonian_equation
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hv : ContMDiffOn Iℂ I ∞ v Scl)
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q) :
    ∀ z ∈ Scl, mfderivWithin Iℂ I v Scl z Complex.I =
      P.complexStructure.freezeSmooth z.im (v z)
        (mfderivWithin Iℂ I v Scl z (1 : ℂ)) := by
  have hCR (z : ℂ) (hz : z ∈ U) :
      mfderiv Iℂ I v z Complex.I =
        P.complexStructure.freezeSmooth z.im (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
    have hN := mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)
      (show U ⊆ Scl from fun _ h ↦ Ioo_subset_Icc_self h)
    let q := L z
    have hq : q ∈ openStrip := hz
    have hm : MDifferentiableAt Iℂ I v (Complex.equivRealProdCLM.symm q) := by
      rw [show Complex.equivRealProdCLM.symm q = z from Complex.equivRealProdCLM.symm_apply_apply z]
      exact (hv.contMDiffAt hN).mdifferentiableAt (by simp)
    have h := hEq q hq
    unfold FloerEquationAt at h
    rw [mfderiv_realRead hm, mfderiv_realRead hm,
      show (fun x ↦ P.hamiltonian (q.2, x)) = fun _ ↦ 0 from funext (hH q.2),
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at h
    have h' : mfderiv Iℂ I v z (1 : ℂ) +
        P.complexStructure.tangentEndomorphism (z.im, v z) (mfderiv Iℂ I v z Complex.I) = 0 := by
      change mfderiv Iℂ I v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z))
          (1 : ℂ) + P.complexStructure.tangentEndomorphism
          (z.im, v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z)))
          (mfderiv Iℂ I v (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z))
            Complex.I) = 0 at h
      rw [Complex.equivRealProdCLM.symm_apply_apply z] at h
      exact h
    have hj := congrArg (P.complexStructure.tangentEndomorphism (z.im, v z)) h'
    rw [map_add, map_zero, P.complexStructure.tangentEndomorphism_apply_apply, ← sub_eq_add_neg] at hj
    change _ = (P.complexStructure.freezeSmooth z.im).toEndomorphism _ _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact (sub_eq_zero.mp hj).symm
  have hv' : ContMDiffOn Iℂ I ∞ v (Scl ∩ univ) := by simpa only [inter_univ] using hv
  have hS := closed_window_equation_of_interior (D := P) isOpen_univ hv'
    (fun z hz ↦ hCR z hz.1)
  simpa only [inter_univ] using hS

private theorem zeroHamiltonian_limit_density_eq_area
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hv : ContMDiffOn Iℂ I ∞ v Scl) {q : R2} (hq : q ∈ openStrip) :
    continuationLimitDensity (ContinuationData.ofStripData P) (realRead v) q =
      boundaryAreaDensity form v Scl (Complex.equivRealProdCLM.symm q) := by
  have hz : Complex.equivRealProdCLM.symm q ∈ U := hq
  have hN := mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)
    (show U ⊆ Scl from fun _ h ↦ Ioo_subset_Icc_self h)
  have hm := (hv.contMDiffAt hN).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [continuationLimitDensity_eq_native, boundaryAreaDensity, mfderivWithin_of_mem_nhds hN,
    mfderiv_realRead hm, mfderiv_realRead hm,
    show (fun x ↦ (ContinuationData.ofStripData P).hamiltonian (q, x)) = fun _ ↦ 0
      from funext (hH q.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  rfl

private theorem closedComplexStrip_ae_eq_interior : Scl =ᵐ[(volume : Measure ℂ)] U := by
  have h₀ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 0)
  have h₁ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 1)
  filter_upwards [h₀,h₁] with z hz₀ hz₁
  exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hz₀.symm,lt_of_le_of_ne h.2 hz₁⟩,
    fun h ↦ Ioo_subset_Icc_self h⟩

private theorem closedRealStrip_ae_eq_interior :
    closedStrip =ᵐ[(volume : Measure R2)] openStrip := by
  filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz
  exact ⟨hz,fun h ↦ Ioo_subset_Icc_self h⟩

/-- Turn actual autonomous finite density on the real source into the
original complex area integral, including the null-strip-edge check. -/
theorem native_zeroHamiltonian_limit_area
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hv : ContMDiffOn Iℂ I ∞ v Scl)
    (hEn : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (realRead v)) closedStrip) :
    IntegrableOn (boundaryAreaDensity form v Scl) Scl ∧
    (∫ z in U, boundaryAreaDensity form v Scl z) =
      ∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P) (realRead v) q := by
  let g := Complex.measurableEquivRealProd.symm
  let ρ := continuationLimitDensity (ContinuationData.ofStripData P) (realRead v)
  let a := boundaryAreaDensity form v Scl
  have hμ : MeasurePreserving g := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : g ⁻¹' U = openStrip := rfl
  have hρg (q : R2) (hq : q ∈ openStrip) : ρ q = a (g q) :=
    zeroHamiltonian_limit_density_eq_area hH hv hq
  have hO : MeasurableSet (openStrip : Set R2) := isOpen_Ioo.measurableSet.preimage continuous_snd.measurable
  have hI : IntegrableOn (a ∘ g) (g ⁻¹' U) := by
    rw [hpre]
    exact (hEn.mono_set (show openStrip ⊆ closedStrip from fun _ h ↦ Ioo_subset_Icc_self h)).congr_fun hρg hO
  constructor
  · have hJ := (hμ.integrableOn_comp_preimage g.measurableEmbedding).1 hI
    rw [IntegrableOn, Measure.restrict_congr_set closedComplexStrip_ae_eq_interior]
    exact hJ
  · calc
      _ = ∫ q in openStrip, a (g q) := (hpre ▸ hμ.setIntegral_preimage_emb g.measurableEmbedding a U).symm
      _ = ∫ q in openStrip, ρ q := setIntegral_congr_fun hO fun q hq ↦ (hρg q hq).symm
      _ = _ := (setIntegral_congr_set closedRealStrip_ae_eq_interior).symm

/-- The actual smooth unpunctured limit is realized without changing its
autonomous equation, either label, its total original energy, or its
compact confinement. The two full chords are literal constant paths. -/
theorem native_zeroHamiltonian_limit_realization_from_data
    (hω : form.IsSymplectic) (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {L₀ L₁ K : Set M} (hK : IsCompact K) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    (hv : ContMDiffOn Iℂ I ∞ v Scl) (hvK : MapsTo v Scl K)
    (hv₀ : ∀ z ∈ Scl, z.im = 0 → v z ∈ L₀)
    (hv₁ : ∀ z ∈ Scl, z.im = 1 → v z ∈ L₁)
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q)
    (hEn : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (realRead v)) closedStrip)
    (hW : AutonomousTailSliceWidth v) :
    ∃ (i o : HamiltonianChord P L₀ L₁) (u : Strip P i o),
      EqOn u.complexMap v Scl ∧ range u.map ⊆ K ∧
      EqOn (stripDensity P u.map)
        (continuationLimitDensity (ContinuationData.ofStripData P) (realRead v)) openStrip ∧
      u.energy = (∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
        (realRead v) q) ∧
      (∀ t, i.val t = i.val chordStart) ∧ (∀ t, o.val t = o.val chordStart) := by
  have hCR := closed_cr_of_zeroHamiltonian_equation hH hv hEq
  obtain ⟨ha,hEa⟩ := native_zeroHamiltonian_limit_area hH hv hEn
  obtain ⟨i,o,u,hu,hd,hE,huK⟩ := exists_homogeneousStrip_of_filled_limit P hω hH
    hK hC₀ hC₁ hDisc hv hCR
    (fun z hz ↦ hv₀ z (show z.im ∈ Icc (0 : ℝ) 1 from hz.symm ▸ ⟨le_rfl, zero_le_one⟩) hz)
    (fun z hz ↦ hv₁ z (show z.im ∈ Icc (0 : ℝ) 1 from hz.symm ▸ ⟨zero_le_one, le_rfl⟩) hz)
    ha hW hvK
  refine ⟨i,o,u,hu,huK,?_,hE.trans hEa,
    Native.Gluing.chord_constant_of_zeroHamiltonian P hH i,
    Native.Gluing.chord_constant_of_zeroHamiltonian P hH o⟩
  intro q hq
  have hz : Complex.equivRealProdCLM.symm q ∈ U := hq
  have h := hd (Complex.equivRealProdCLM.symm q) hz
  rw [Strip.complexDensity, indicator_of_mem (by
    change L (Complex.equivRealProdCLM.symm q) ∈ openStrip
    rwa [ContinuousLinearEquiv.apply_symm_apply])] at h
  rw [show L (Complex.equivRealProdCLM.symm q) = q from Complex.equivRealProdCLM.apply_symm_apply q] at h
  exact h.trans (zeroHamiltonian_limit_density_eq_area hH hv hq).symm

end Readback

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
local notation "Lfix" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB

omit [Fintype V] in
/-- The selected escape sign reads the actual stationary incoming or
outgoing profile; reversal exchanges the two labels, and nothing else. -/
theorem retained_cylindrical_tail_lower_eq
    (G : Graph V E) (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (a : Dart E → Vec3) (forward positive : Bool) :
    movingLowerTrack G edge hRef upper hUpper W a forward (if positive then chordFinish else chordStart) =
      cobordismFixedBoundaryLower
        (if positive = forward then W.incomingProfile else W.outgoingProfile)
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) := by
  cases forward <;> cases positive <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      movingLowerTrack,movingProfile,movingBoundaryClock_chordStart,movingBoundaryClock_chordFinish] <;>
    congr 1 <;> funext x <;> simp [PlanarGraphContinuation.height]

/-- At the exact original fixed retained datum, either escaping direction
has a discrete intersection, with the original upper support and without
discarding any of the incoming crossing fibres. -/
theorem retained_cylindrical_tail_finite_chords
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool) :
    Finite (HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support)) := by
  rw [retained_cylindrical_tail_lower_eq G edge hRef upper hUpper WB a forward positive,K.upper_support]
  split_ifs
  · exact retainedData_incoming_chords_finite hQ W s p b he
  · exact retainedData_outgoing_chords_finite hQ W s p b

/-- Realization for the literal selected cylindrical continuation end. The
closed labels, finite chord carrier, exact zero Hamiltonian and compact
confinement are the original retained geometry. The limit's two chords,
its integral and its compactified strip all belong to that same carrier. -/
theorem retained_cylindrical_unpunctured_limit_realization_from_data
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool)
    {v : ℂ → Target}
    (hv : ContMDiffOn Iℂ Iret ∞ v Scl) (hvK : MapsTo v Scl Bret)
    (hv₀ : ∀ z ∈ Scl, z.im = 0 → v z ∈ Lret (if positive then chordFinish else chordStart))
    (hv₁ : ∀ z ∈ Scl, z.im = 1 → v z ∈ (upperBrane edge hR s).support)
    (hEq : ∀ q ∈ Floer.openStrip, FloerEquationAt Aret v q)
    (hEn : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData Aret)
      (realRead v)) Floer.closedStrip)
    (hWidth : AutonomousTailSliceWidth v) :
    ∃ (i o : HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support))
      (u : Strip Aret i o),
      EqOn u.complexMap v Scl ∧ range u.map ⊆ Bret ∧
      EqOn (stripDensity Aret u.map)
        (continuationLimitDensity (ContinuationData.ofStripData Aret) (realRead v)) Floer.openStrip ∧
      u.energy = (∫ q in Floer.closedStrip, continuationLimitDensity (ContinuationData.ofStripData Aret)
        (realRead v) q) ∧
      (∀ t, i.val t = i.val chordStart) ∧ (∀ t, o.val t = o.val chordStart) := by
  let c : ChordInterval := if positive then chordFinish else chordStart
  let D := originalHeightData hRef upper hUpper a (∅,false)
  have hClosedLower : IsClosed (Lret c) := by
    rw [K.lower_slice_support c]
    exact (lowerBrane_isProperMap G φ edge D (K.lower_slice_smooth c)).isClosedMap.isClosed_range
  have hClosedUpper : IsClosed ((upperBrane edge hR s).support) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hZero := retainedData_hamiltonian_zero hQ W s p b
  exact native_zeroHamiltonian_limit_realization_from_data
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
    hZero (isCompact_cylindricalCompactPerturbationRegion edge WB)
    hClosedLower hClosedUpper
    (finite_inter_of_finite_chords hZero (retained_cylindrical_tail_finite_chords hQ W s p b K he positive)).isDiscrete
    hv hvK hv₀ hv₁ hEq hEn hWidth

/-- The selected realization applied directly to the exact native
escaping-window limit, with no different sequence or source map. -/
theorem retained_cylindrical_unpunctured_limit_realization
    (K : Family G φ edge hRef upper hUpper hR WB s a Aret forward)
    (he : edge ∉ s) (positive : Bool)
    {w : ℕ → ℂ → Target} {v : ℂ → Target}
    (hLim : NativeEscapingLimit Aret (Lret (if positive then chordFinish else chordStart))
      ((upperBrane edge hR s).support) Bret w ∅ v)
    (hEn : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData Aret)
      (realRead v)) Floer.closedStrip)
    (hWidth : AutonomousTailSliceWidth v) :
    ∃ (i o : HamiltonianChord Aret (Lret (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support))
      (u : Strip Aret i o),
      EqOn u.complexMap v Scl ∧ range u.map ⊆ Bret ∧
      EqOn (stripDensity Aret u.map)
        (continuationLimitDensity (ContinuationData.ofStripData Aret) (realRead v)) Floer.openStrip ∧
      u.energy = (∫ q in Floer.closedStrip, continuationLimitDensity (ContinuationData.ofStripData Aret)
        (realRead v) q) ∧
      (∀ t, i.val t = i.val chordStart) ∧ (∀ t, o.val t = o.val chordStart) := by
  obtain ⟨hv,hvK,_,hv₀,hv₁,hEq,_⟩ := hLim
  have hEmpty : complexUnpunctured (∅ : Finset R2) = Scl := by simp [complexUnpunctured]
  rw [hEmpty] at hv hvK hv₀ hv₁
  exact retained_cylindrical_unpunctured_limit_realization_from_data hQ W s p b K he positive
    hv hvK hv₀ hv₁ (fun q hq ↦ hEq q hq (by simp)) hEn hWidth

end RetainedCylinder

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_limit_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_limit_area

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_limit_realization_from_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_limit_realization_from_data

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_tail_lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_tail_lower_eq

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_tail_finite_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_tail_finite_chords

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_limit_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_limit_realization

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_limit_realization_from_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_unpunctured_limit_realization_from_data
