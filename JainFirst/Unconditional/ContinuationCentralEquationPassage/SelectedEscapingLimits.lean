module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Unconditional.ContinuationEndWindowPassage.SelectedTargets
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback

/-! Exact autonomous end limits for the original selected cylindrical
comparison member, in either continuation direction and either escaping
direction. Original confinement, coefficients and labelled branes are used. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open ContinuationEndWindowPassage Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "R2" => (ℝ × ℝ)
local notation "Iₘ" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))

section Selected

variable
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a_cyl : Dart E → Vec3) (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a_cyl A forward)

local notation "L" => movingLowerTrack G edge hRef upper hUpper W a_cyl forward
local notation "B" => cylindricalCompactPerturbationRegion edge W

/-- The selected ray contains exactly the same endpoint coefficients and both
literal labels as the fixed selected continuation member. -/
theorem selected_cylindrical_exact_endpoint_ray (b : HilbertParameters) (positive : Bool) :
    (if positive then Ici (1 : ℝ) else Iic 0) ⊆
      exactEndpointLocus (K.family.data b) A L (fun _ ↦ ((upperBrane edge hR s).support))
        (L (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support) := by
  intro r hr
  cases positive with
  | false =>
    change r ≤ 0 at hr
    let h := K.family.exact_negative b
    refine ⟨h.hamiltonian r hr,h.complexStructure r hr,?_,rfl⟩
    exact (K.lower_negative_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩)).trans
      (K.lower_negative_collar chordStart (Or.inl rfl)).symm
  | true =>
    change 1 ≤ r at hr
    let h := K.family.exact_positive b
    refine ⟨h.hamiltonian r hr,h.complexStructure r hr,?_,rfl⟩
    exact (K.lower_positive_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩)).trans
      (K.lower_positive_collar chordFinish (Or.inl rfl)).symm

/-- This threshold cap depends only on the exact selected cylindrical
endpoint. Any smaller positive threshold works, so distinct levels can use
one common accounting threshold. No new endpoint strip is assumed. -/
theorem selected_cylindrical_escaping_limits
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (b : HilbertParameters) (positive : Bool) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord A (L chordFinish) ((upperBrane edge hR s).support)}
        {output : HamiltonianChord A (L chordStart) ((upperBrane edge hR s).support)}
        (u : ℕ → ContinuationStrip (K.family.data b) L (fun _ ↦ ((upperBrane edge hR s).support)) input.val output.val)
        (a : ℕ → ℝ), Tendsto a atTop (if positive then atTop else atBot) →
        ∀ {S : ℝ}, (∀ n, (u n).energy ≤ S) →
        ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M),
          StrictMono σ ∧ (↑Z : Set R2) ⊆ Floer.closedStrip ∧ (Z.card : ℝ) * ε ≤ S ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
            ε ≤ ∫ q in relativeBall z r,
              continuationDensity (K.family.data b) (u (σ n)).map (q + (a (σ n),0))) ∧
          NativeEscapingLimit A (L (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support) B
            (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) Z v := by
  let c : ChordInterval := if positive then chordFinish else chordStart
  let H := originalHeightData hRef upper hUpper a_cyl (∅,false)
  let L₀ := lowerBrane G φ edge H (K.lower_slice_smooth c)
  let U₀ := upperBrane edge hR s
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U₀.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge H _
  let _ : IsManifold U₀.model ∞ U₀.carrier := upperBrane_isManifold edge hR s
  have hLagL : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge H _
  have hLagU : hf.IsLagrangianEmbedding U₀.model U₀.embedding := upperBrane_isLagrangian edge hR s
  have hRangeL : range L₀.embedding = L c := (K.lower_slice_support c).symm
  have hRangeU : range U₀.embedding = ((upperBrane edge hR s).support) := rfl
  have hCL : IsClosed (L c) := by
    rw [← hRangeL]
    exact (lowerBrane_isProperMap G φ edge H (K.lower_slice_smooth c)).isClosedMap.isClosed_range
  have hCU : IsClosed ((upperBrane edge hR s).support) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hB : IsCompact B := isCompact_cylindricalCompactPerturbationRegion edge W
  let eL : SmoothEmbedding L₀.model Iₘ ∞ L₀.carrier M :=
    ⟨⟨L₀.embedding,hLagL.isImmersion.contMDiff⟩,hLagL.isSmoothEmbedding⟩
  let eU : SmoothEmbedding U₀.model Iₘ ∞ U₀.carrier M :=
    ⟨⟨U₀.embedding,hLagU.isImmersion.contMDiff⟩,hLagU.isSmoothEmbedding⟩
  obtain ⟨δ,hδ,hEnd⟩ := cylindrical_endpoint_window_passage RD eL eU
    hRangeL hRangeU A hZero hLagL hLagU hCL hCU hB
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ input output u a ha S hS
  have hEnd' : EscapingEndpointPassageAt A (L c) ((upperBrane edge hR s).support) B ε := by
    intro D' lower' upper' input' output' w a' Z hw hEx hSmall
    apply hEnd w a' Z hw hEx
    intro z hz
    obtain ⟨r,hr,hE⟩ := hSmall z hz
    exact ⟨r,hr,hE.mono fun _ hn ↦ hn.trans_le hεδ⟩
  have hConf n : MapsTo (stripMap (compactStripShift (a n) (u n).map)) Floer.closedStrip B := by
    intro z _
    rw [stripMap_compactStripShift]
    exact K.uniform_confinement b (u n) _
  have hRay : (if positive then Ici (if positive then (1 : ℝ) else 0) else
      Iic (if positive then (1 : ℝ) else 0)) ⊆
        exactEndpointLocus (K.family.data b) A L (fun _ ↦ ((upperBrane edge hR s).support)) (L c) ((upperBrane edge hR s).support) := by
    cases positive with
    | false =>
      simpa only [c, Bool.false_eq_true, ite_false] using
        selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR W s a_cyl A forward K b false
    | true =>
      simpa only [c, ite_true] using
        selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR W s a_cyl A forward K b true
  have hExact := eventually_exact_endpoint_windows_of_escape positive hRay ha
  exact escaping_concentration_and_endpoint_limit hε hEnd' u a hS hConf hExact

end Selected

section Retained

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a_cyl : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a_cyl Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a_cyl Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB a_cyl forward
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB

/-- Literal retained-member specialization. The selected datum's zero
Hamiltonian and both retained collars are discharged by the original data,
not added as hypotheses. The comparison parameter is held fixed. -/
theorem retained_cylindrical_escaping_limits
    (K : Family G φ edge hRef upper hUpper hR WB s a_cyl Aret forward)
    (c : HilbertParameters) (positive : Bool) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∀ {input : HamiltonianChord Aret (Lret chordFinish) ((upperBrane edge hR s).support)}
        {output : HamiltonianChord Aret (Lret chordStart) ((upperBrane edge hR s).support)}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ ((upperBrane edge hR s).support)) input.val output.val)
        (a : ℕ → ℝ), Tendsto a atTop (if positive then atTop else atBot) →
        ∀ {S : ℝ}, (∀ n, (u n).energy ≤ S) →
        ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M),
          StrictMono σ ∧ (↑Z : Set R2) ⊆ Floer.closedStrip ∧ (Z.card : ℝ) * ε ≤ S ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
            ε ≤ ∫ q in relativeBall z r,
              continuationDensity (K.family.data c) (u (σ n)).map (q + (a (σ n),0))) ∧
          NativeEscapingLimit Aret (Lret (if positive then chordFinish else chordStart)) ((upperBrane edge hR s).support) Bret
            (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) Z v :=
  selected_cylindrical_escaping_limits G φ edge hRef upper hUpper hR WB s a_cyl Aret forward K
    (retainedData_hamiltonian_zero hQ W s p b) c positive

end Retained

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_exact_endpoint_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_exact_endpoint_ray

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_escaping_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_escaping_limits

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_escaping_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_escaping_limits
