module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.CompletedEndpointFilling
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingProfileRefinement
public import Mathlib.Topology.Algebra.Module.Cardinality
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-! The exact selected compact end fibres consume completed native levels
on the clock supplied by extraction and removal. Equality away from the
original finite punctures is enough to fix both complete chord paths. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.StripCompactness JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "R2" => (ℝ × ℝ)
local notation "ρ" => Complex.equivRealProdCLM

private theorem complexStrip_subset_closure_unpunctured (Z : Finset R2) :
    complexStrip ⊆ closure (complexUnpunctured Z) := by
  let O : Set ℂ := Complex.im ⁻¹' Ioo (0 : ℝ) 1
  let R : Set ℂ := ρ ⁻¹' (Z : Set R2)
  have hR : R.Finite := Z.finite_toSet.preimage Complex.equivRealProdCLM.injective.injOn
  have hd : Dense Rᶜ := hR.countable.dense_compl ℝ
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hc : closure O = complexStrip := by
    rw [show O = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  rw [← hc]
  apply closure_minimal _ isClosed_closure
  exact (hd.open_subset_closure_inter hO).trans (closure_mono fun z hz ↦
    ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)

section Uniqueness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {i o i' o' : HamiltonianChord P L₀ L₁}

/-- Two completed native solutions of the same autonomous datum cannot
have different complete input or output paths if they realize the same
original escaping map off its finite concentration set. -/
theorem native_completed_level_unique_off_original_punctures
    {Z : Finset R2} {v : ℂ → M}
    (w : Strip P i o) (w' : Strip P i' o')
    (hw : EqOn w.complexMap v (complexUnpunctured Z))
    (hw' : EqOn w'.complexMap v (complexUnpunctured Z)) :
    w.map = w'.map ∧ i = i' ∧ o = o' := by
  have hEq : EqOn w.complexMap w'.complexMap (complexUnpunctured Z) :=
    fun _ hz ↦ (hw hz).trans (hw' hz).symm
  exact native_endpoint_completion_unique_full_chords w w'
    (hEq.of_subset_closure w.complexMap_smooth.continuousOn w'.complexMap_smooth.continuousOn
      inter_subset_left (complexStrip_subset_closure_unpunctured Z))

end Uniqueness

section Profile

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

/-- On the original selected fixed compact member, a filled escaping level
with complete chords lies in its own rigid fibre when its native orbit is
isolated. The exact shifted maps of the original sequence retain all jets,
the escape and the actual window/point charges on the original clock. This
does not assert that a higher-index completed level is rigid. -/
theorem fixedCompact_completed_rigid_profile
    {Pneg Ppos : StripData Ω} (K : CompactContinuationFamily (E := E) Pneg Ppos)
    (c : HilbertParameters) (L₀ L₁ : Set X)
    (hCompact : SignedRigidEndCompactification (K.family.data c) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun positive ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁))
    {positive : Bool}
    {input output : C(ChordInterval, X)}
    {u : ℕ → ContinuationStrip (K.family.data c) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ A χ : ℝ}
    {Z : Finset R2} {v : ℂ → X} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile (if positive then Ppos else Pneg) L₀ L₁ univ
      u σ a positive δ A χ Z v Q R)
    {filled : R2 → X}
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData
      (if positive then Ppos else Pneg)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z (realRead v) filled)
    {x y : HamiltonianChord (if positive then Ppos else Pneg) L₀ L₁}
    (w : {w : Strip (if positive then Ppos else Pneg) x y // w.Nonstationary})
    (hw : EqOn (stripMap w.val.map) filled closedStrip)
    (hIso : IsOpen ({stripPoint (if positive then Ppos else Pneg) x y w} : Set (StripModuli x y))) :
    NativeEscapingProfile (if positive then Ppos else Pneg) L₀ L₁ univ
      u σ a positive δ A χ Z w.val.complexMap Q R ∧
    IsCompact {q : StripModuli x y | IsOpen ({q} : Set (StripModuli x y))} ∧
    stripPoint (if positive then Ppos else Pneg) x y w ∈
      {q : StripModuli x y | IsOpen ({q} : Set (StripModuli x y))} := by
  obtain ⟨hVal,hJets⟩ := native_completed_convergence_of_original_filling h.limit hFill w.val hw
  refine ⟨⟨h.strict_subsequence, h.escape, h.exact_windows, h.concentration_in_strip,
    h.concentration_cost, h.concentration_mass, ?_, h.window_charge⟩,
    hCompact.isCompact_fibre positive x y, hIso⟩
  have hr : realRead w.val.complexMap = stripMap w.val.map := by
    funext z
    change stripMap w.val.map (ρ (Complex.equivRealProdCLM.symm z)) = stripMap w.val.map z
    rw [Complex.equivRealProdCLM.apply_symm_apply]
  refine ⟨w.val.complexMap_smooth.mono inter_subset_left, mapsTo_univ _ _, hVal, ?_, ?_, ?_, hJets⟩
  · intro z _ hz
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz)
    rw [hz']
    exact w.val.complexMap_lower z.re
  · intro z _ hz
    have hz' : z = (z.re : ℂ) + Complex.I := Complex.ext (by simp) (by simpa using hz)
    rw [hz']
    exact w.val.complexMap_upper z.re
  · intro z hz _
    unfold FloerEquationAt
    rw [hr]
    exact w.val.equation z hz

end Profile

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_level_unique_off_original_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.native_completed_level_unique_off_original_punctures

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_completed_rigid_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_completed_rigid_profile
