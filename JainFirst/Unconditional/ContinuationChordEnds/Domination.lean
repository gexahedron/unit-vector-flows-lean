module

public import JainFirst.Unconditional.ContinuationChordEnds.Reading
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.TangentCompactDominance
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Domination of the embedded derivative by the endpoint energy, on a noncompact target

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

On a compact subset of the target, the squared norm of the derivative of a smooth ambient map `ι` is
dominated, uniformly in the time `t ∈ [0, 1]`, by the tame quadratic form `ω(ξ, J_t ξ)` of an autonomous
strip datum (`exists_strip_tangent_domination`). The time dependence is absorbed by the product
reference structure on `ℝ² × M` (the standard block of TauCeti, with the native vertical family), to
which the compact-base domination `exists_uniform_tangent_quadratic_domination` of
ContinuationCentralSmallEnergy/TangentCompactDominance.lean applies. For zero Hamiltonian, the
endpoint equation turns this into the pointwise bound of the time derivative of `ι ∘ v` by the
endpoint density (`norm_timeDerivative_sq_le_density`).
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, ℝ × ℝ) I
local notation "TG" => TangentBundle Ig (R2 × M)

/-- The native vertical family of a continuation datum is smooth on `ℝ² × M`. -/
theorem continuationVerticalSmooth (D : ContinuationData form) :
    ContMDiff Ig (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : R2 × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (((D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2).toLinearMap.toContinuousLinearMap)) := by
  refine D.complexStructure.contMDiff_tangentEndomorphism.congr ?_
  intro p
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change (D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2 v =
    D.complexStructure.tangentEndomorphism p v
  erw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

/-- The reference block structure on `ℝ² × M`: standard on the plane, the native family vertically. -/
def referenceStructure (D : ContinuationData form) : SmoothAlmostComplexStructure Ig (R2 × M) :=
  SmoothAlmostComplexStructure.prodFamily (AlmostComplexStructure.product ℝ).constSmooth
    (fun p : R2 × M ↦ (D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2)
    (continuationVerticalSmooth D)

/-- The reference product form `ds ∧ dt + ω` on `ℝ² × M`. -/
def referenceForm (form : SmoothTwoForm I M) : SmoothTwoForm Ig (R2 × M) :=
  (stdSymplecticForm (V := ℝ)).constSmooth.prod form

theorem referenceForm_pairing (D : ContinuationData form) (p : R2 × M)
    (v : TangentSpace Ig p) :
    (referenceForm form).eval₂ p v (referenceStructure D p v) =
      (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1).1 ^ 2 +
        (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1).2 ^ 2 +
        form.eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (D.complexStructure.tangentEndomorphism p (Manifold.tangentSpaceProdEquiv p v).2) := by
  rw [referenceForm, referenceStructure,
    SmoothAlmostComplexStructure.eval₂_prod_prodFamily_standard]
  congr 1
  erw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

theorem referenceForm_tame (D : ContinuationData form) (p : R2 × M) (v : TangentSpace Ig p)
    (hv : v ≠ 0) : 0 < (referenceForm form).eval₂ p v (referenceStructure D p v) := by
  rw [referenceForm_pairing]
  set w := Manifold.tangentSpaceProdEquiv p v
  by_cases h2 : w.2 = 0
  · have h1 : w.1 ≠ 0 := by
      intro h1
      apply hv
      apply (Manifold.tangentSpaceProdEquiv p).injective
      rw [map_zero]
      exact Prod.ext h1 h2
    have h1' : NormedSpace.fromTangentSpace p.1 w.1 ≠ 0 := by
      intro h; exact h1 h
    have hpos : 0 < (NormedSpace.fromTangentSpace p.1 w.1).1 ^ 2 +
        (NormedSpace.fromTangentSpace p.1 w.1).2 ^ 2 := by
      rcases ne_or_eq (NormedSpace.fromTangentSpace p.1 w.1).1 0 with h | h
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        positivity
      · have h' : (NormedSpace.fromTangentSpace p.1 w.1).2 ≠ 0 := by
          intro h''
          exact h1' (Prod.ext h h'')
        have := pow_pos (abs_pos.2 h') 2
        rw [sq_abs] at this
        positivity
    rw [h2, map_zero, SmoothBundleForm.eval₂_self, add_zero]
    exact hpos
  · exact add_pos_of_nonneg_of_pos (by positivity) (D.tame p.1 p.2 w.2 h2)

theorem referenceForm_homogeneous (D : ContinuationData form) :
    TangentQuadraticHomogeneous
      (fun v : TG ↦ (referenceForm form).eval₂ v.1 v.2 (referenceStructure D v.1 v.2)) := by
  intro p v a
  change (referenceForm form).eval₂ p (a • v) (referenceStructure D p (a • v)) =
    a ^ 2 * (referenceForm form).eval₂ p v (referenceStructure D p v)
  simp only [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The derivative of an ambient map `ι : M → Y`, read in the ambient vector space `Y`. -/
def ambientDerivative (ι : M → Y) (x : M) (ξ : TangentSpace I x) : Y :=
  NormedSpace.fromTangentSpace (ι x) (mfderiv I 𝓘(ℝ, Y) ι x ξ)

theorem ambientDerivative_smul (ι : M → Y) (x : M) (a : ℝ) (ξ : TangentSpace I x) :
    ambientDerivative ι x (a • ξ) = a • ambientDerivative ι x ξ := by
  simp only [ambientDerivative, map_smul]

/-- The squared norm of the embedded vertical derivative is a continuous quadratic quantity on the
tangent bundle of `ℝ² × M`. -/
theorem continuous_embedded_vertical {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) :
    Continuous (fun v : TG ↦ ‖ambientDerivative ι v.1.2
      (Manifold.tangentSpaceProdEquiv v.1 v.2).2‖ ^ 2) := by
  have hg : ContMDiff Ig 𝓘(ℝ, Y) 1 (ι ∘ (Prod.snd : R2 × M → M)) := hι.comp contMDiff_snd
  have hT := hg.continuous_tangentMap le_rfl
  have hfib : Continuous (fun w : TangentBundle 𝓘(ℝ, Y) Y ↦
      ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Y))) w).2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Y))).continuous
  refine ((hfib.comp hT).norm.pow 2).congr ?_
  intro v
  have key : ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Y)))
      (tangentMap Ig 𝓘(ℝ, Y) (ι ∘ (Prod.snd : R2 × M → M)) v)).2 =
      ambientDerivative ι v.1.2 (Manifold.tangentSpaceProdEquiv v.1 v.2).2 := by
    rw [tangentBundleModelSpaceHomeomorph_coe]
    change (mfderiv Ig 𝓘(ℝ, Y) (ι ∘ (Prod.snd : R2 × M → M)) v.1 v.2 : Y) = _
    rw [mfderiv_comp v.1 ((hι.mdifferentiable one_ne_zero) v.1.2) mdifferentiableAt_snd,
      mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply, ambientDerivative]
    rfl
  exact congrArg (fun y : Y ↦ ‖y‖ ^ 2) key

theorem embedded_vertical_homogeneous (ι : M → Y) :
    TangentQuadraticHomogeneous (fun v : TG ↦ ‖ambientDerivative ι v.1.2
      (Manifold.tangentSpaceProdEquiv v.1 v.2).2‖ ^ 2) := by
  intro p v a
  change ‖ambientDerivative ι p.2 (Manifold.tangentSpaceProdEquiv p (a • v)).2‖ ^ 2 =
    a ^ 2 * ‖ambientDerivative ι p.2 (Manifold.tangentSpaceProdEquiv p v).2‖ ^ 2
  rw [map_smul, Prod.smul_snd, ambientDerivative_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]

/-- **Compact domination for a continuation datum.** On a compact set of `ℝ² × M`, the squared norm
of `dι` is at most a constant times the tame quadratic form of the native family. -/
theorem exists_continuation_tangent_domination (D : ContinuationData form) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) {Kp : Set (R2 × M)} (hKp : IsCompact Kp) :
    ∃ C > 0, ∀ p ∈ Kp, ∀ ξ : TangentSpace I p.2,
      ‖ambientDerivative ι p.2 ξ‖ ^ 2 ≤
        C * form.eval₂ p.2 ξ (D.complexStructure.tangentEndomorphism p ξ) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle (referenceForm form) (referenceStructure D))
    (continuous_embedded_vertical hι)
    (referenceForm_homogeneous D) (embedded_vertical_homogeneous ι)
    (fun p v hv ↦ referenceForm_tame D p v hv) hKp
  refine ⟨C, hC, fun p hp ξ ↦ ?_⟩
  let v : TangentSpace Ig p := (Manifold.tangentSpaceProdEquiv p).symm (0, ξ)
  have hv := h p hp v
  have hv1 : (Manifold.tangentSpaceProdEquiv p v) = (0, ξ) :=
    (Manifold.tangentSpaceProdEquiv p).apply_symm_apply _
  change ‖ambientDerivative ι p.2 (Manifold.tangentSpaceProdEquiv p v).2‖ ^ 2 ≤
    C * (referenceForm form).eval₂ p v (referenceStructure D p v) at hv
  rw [referenceForm_pairing, hv1] at hv
  simpa only [map_zero, Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] using hv

/-- The native family of `ofStripData` is the time family of the strip datum. -/
theorem ofStripData_tangentEndomorphism (A : StripData form) (p : R2 × M)
    (ξ : TangentSpace I p.2) :
    (ContinuationData.ofStripData A).complexStructure.tangentEndomorphism p ξ =
      A.complexStructure.tangentEndomorphism (p.1.2, p.2) ξ := by
  simp only [ContinuationData.ofStripData, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp, ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- **Compact domination for a strip datum, uniform in time.** -/
theorem exists_strip_tangent_domination (A : StripData form) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) {Kc : Set M} (hKc : IsCompact Kc) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Kc, ∀ ξ : TangentSpace I x,
      ‖ambientDerivative ι x ξ‖ ^ 2 ≤
        C * form.eval₂ x ξ (A.complexStructure.tangentEndomorphism (t, x) ξ) := by
  have hKp : IsCompact ((({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ×ˢ Kc) :=
    (isCompact_singleton.prod isCompact_Icc).prod hKc
  obtain ⟨C, hC, h⟩ := exists_continuation_tangent_domination
    (ContinuationData.ofStripData A) hι hKp
  refine ⟨C, hC, fun t ht x hx ξ ↦ ?_⟩
  have := h ((0, t), x) ⟨⟨rfl, ht⟩, hx⟩ ξ
  rwa [ofStripData_tangentEndomorphism] at this

/-- **Pointwise domination of the time derivative by the density, zero Hamiltonian.** At an interior
point where the endpoint equation holds, the squared norm of the time derivative of `ι ∘ v` within the
closed strip is at most the domination constant times the endpoint density. -/
theorem norm_timeDerivative_sq_le_density {A : StripData form}
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    {Kc : Set M} {C : ℝ}
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Kc, ∀ ξ : TangentSpace I x,
      ‖ambientDerivative ι x ξ‖ ^ 2 ≤
        C * form.eval₂ x ξ (A.complexStructure.tangentEndomorphism (t, x) ξ))
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) {z : R2} (hz : z ∈ openStrip)
    (hvK : v z ∈ Kc) (h : StripEquationAt A v z) :
    ‖fderivWithin ℝ (ι ∘ v) closedStrip z (0, 1)‖ ^ 2 ≤ C * stripRawDensity A v z := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hnhds : closedStrip ∈ 𝓝 z :=
    Filter.mem_of_superset (hopen.mem_nhds hz) (fun _ hq ↦ Ioo_subset_Icc_self hq)
  have hvd : MDifferentiableAt IR I v z :=
    ((hv.contMDiffAt hnhds).mdifferentiableAt (by simp))
  have hιd : MDifferentiableAt I 𝓘(ℝ, Y) ι (v z) := (hι.mdifferentiable one_ne_zero) (v z)
  have hfd : fderivWithin ℝ (ι ∘ v) closedStrip z (0, 1) =
      ambientDerivative ι (v z) (mfderiv IR I v z (0, 1)) := by
    have hc := mfderiv_comp z hιd hvd
    rw [mfderiv_eq_fderiv] at hc
    have hc' := DFunLike.congr_fun hc (0, 1)
    rw [fderivWithin_of_mem_nhds hnhds]
    exact hc'
  have ht := time_eq_of_zeroH hA h
  have hdens := stripRawDensity_eq_of_zeroH hA h
  have hz2 : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hd := hdom z.2 hz2 (v z) hvK (mfderiv IR I v z (0, 1))
  rw [hfd]
  refine hd.trans_eq ?_
  rw [hdens, ht, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply]
  congr 1
  rw [SmoothBundleForm.eval₂_swap form (v z)
    (A.complexStructure.tangentEndomorphism (z.2, v z) (mfderiv IR I v z (1, 0)))]
  simp only [← SmoothForm.bilinFormAt_apply, map_neg, LinearMap.neg_apply, neg_neg]

end JainFirst.Unconditional.ContinuationChordEnds
