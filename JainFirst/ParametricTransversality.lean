module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Fredholm parametric transversality

For finite-dimensional real parameter spaces, the critical values of the parameter projection
from the universal level set have Haar measure zero. The state and target spaces can be Banach:
the implicit-function chart of the universal level set has finite-dimensional model, because the
partial derivative is Fredholm and there are finitely many parameter directions. The dimension
difference for the parameter projection is exactly the index of the partial derivative.

The residual version allows Banach parameter spaces. Both results apply to a designated set of
solutions and to countably many equations with a common parameter space.
-/

public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Module Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

variable {X P Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace P] [CompleteSpace Y] in
/-- The derivative of a fixed-parameter slice is the state part of the total derivative. -/
theorem fderiv_fixedParameter {f : X × P → Y} {x : X} {p : P}
    (hf : DifferentiableAt ℝ f (x, p)) :
    fderiv ℝ (fun x' ↦ f (x', p)) x =
      (fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P) :=
  (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x p)).fderiv

section Haar

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  (μ : Measure P) [IsAddHaarMeasure μ]

private theorem exists_nhds_measure_badParameters_eq_zero
    {f : X × P → Y} {c : Y} {k : ℕ∞ω} {x : X} {p : P}
    (hcont : ContDiffAt ℝ k f (x, p))
    (hFred : ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (htotal : Surjective (fderiv ℝ f (x, p))) (hx : f (x, p) = c)
    (hk : (((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 :
      ℕ) ≤ k) :
    ∃ U ∈ 𝓝 (x, p), μ {q | ¬ IsRegularParameterOn f U c q} = 0 := by
  let T := fderiv ℝ f (x, p)
  let A := T.comp (ContinuousLinearMap.inl ℝ X P)
  let B := T.comp (ContinuousLinearMap.inr ℝ X P)
  have hcop : A.coprod B = T := ContinuousLinearMap.coprod_comp_inl_inr T
  have hsurj : Surjective (A.coprod B) := by rwa [hcop]
  let : FiniteDimensional ℝ A.ker := hFred.finite_ker
  let : FiniteDimensional ℝ (Y ⧸ A.range) := hFred.finite_coker
  let : FiniteDimensional ℝ (A.coprod B).ker := A.finiteDimensional_ker_coprod B
  have hdim : ((finrank ℝ (A.coprod B).ker : ℤ) - finrank ℝ P) = A.index := by
    rw [← (A.coprod B).index_of_surjective hsurj, A.index_coprod B, add_sub_cancel_right]
  let m := A.index.toNat + 1
  have hm : (m : ℕ∞ω) ≤ k := hk
  have hm0 : (m : ℕ∞ω) ≠ 0 := by simp [m]
  have hmfinite : (m : ℕ∞ω) ≠ ∞ := by simp
  have hstrict : HasStrictFDerivAt f (A.coprod B) (x, p) := by
    rw [hcop]
    exact (hcont.of_le hm).hasStrictFDerivAt_fderiv hm0
  have hker := hFred.closedComplemented_ker_coprod hsurj
  let Φ := levelSetChart hstrict (LinearMap.range_eq_top.mpr hsurj) hker hx
  let g := levelSetParameterMap hstrict hsurj hker hx
  have hg : ContDiffAt ℝ m g 0 :=
    contDiffAt_levelSetParameterMap hstrict (hcont.of_le hm) hsurj hker hx
  have hgorder : ((finrank ℝ (A.coprod B).ker - finrank ℝ P + 1 : ℕ) : ℕ∞ω) ≤ m := by
    exact_mod_cast (show finrank ℝ (A.coprod B).ker - finrank ℝ P + 1 ≤ m by dsimp [m]; omega)
  obtain ⟨V, hVdiff, hVopen, hV0⟩ := eventually_nhds_iff.1 (hg.eventually hmfinite)
  have hVnull : μ (g '' (V ∩ {v | ¬ Surjective (fderiv ℝ g v)})) = 0 :=
    TauCeti.addHaar_image_criticalPoints_eq_zero μ (fun v hv ↦ hVdiff v hv) hgorder
  have hdiff : ∀ᶠ z in 𝓝 (x, p), DifferentiableAt ℝ f z :=
    ((hcont.of_le hm).eventually hmfinite).mono fun _ h ↦ h.differentiableAt hm0
  obtain ⟨W, hW, hWopen, hW0⟩ := eventually_nhds_iff.1
    (eventually_mem_target_and_surjective_fderiv_levelSetParameterMap_iff
      hstrict hdiff hsurj hker hx)
  obtain ⟨U, hU, hΦ⟩ := exists_mem_nhds_forall_mem_source_and_levelSetChart_mem
    hstrict (LinearMap.range_eq_top.mpr hsurj) hker hx
    (inter_mem (hVopen.mem_nhds hV0) (hWopen.mem_nhds hW0))
  refine ⟨U, hU, measure_mono_null ?_ hVnull⟩
  intro q hq
  rw [mem_ofPred_eq, isRegularParameterOn_iff] at hq
  push Not at hq
  obtain ⟨y, hyU, hyc, hybad⟩ := hq
  let z : {z | f z = c} := ⟨(y, q), hyc⟩
  obtain ⟨hz, hzV, hzW⟩ := hΦ z hyU
  refine ⟨Φ z, ⟨hzV, fun hs ↦ hybad ?_⟩,
    levelSetParameterMap_levelSetChart hstrict hsurj hker hx hz⟩
  have hs' := (hW _ hzW).2.1 hs
  rwa [Φ.left_inv hz] at hs'

/-- Almost every finite-dimensional parameter is regular on `U` for additive Haar measure.
The smoothness and Fredholm hypotheses are only required at solutions in `U`. The order must
exceed the nonnegative part of the partial index at each such solution. -/
theorem ae_isRegularParameterOn_of_fredholm [SecondCountableTopology (X × P)]
    {f : X × P → Y} {U : Set (X × P)} {c : Y} {k : ℕ∞ω}
    (hcont : ∀ z ∈ U, f z = c → ContDiffAt ℝ k f z)
    (hFred : ∀ z ∈ U, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (htotal : ∀ z ∈ U, f z = c → Surjective (fderiv ℝ f z))
    (hk : ∀ z ∈ U, f z = c →
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤ k) :
    ∀ᵐ p ∂μ, IsRegularParameterOn f U c p := by
  let S := {z : X × P | z ∈ U ∧ f z = c ∧
    ¬ Surjective ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P))}
  apply ae_iff.2
  have heq : {p | ¬ IsRegularParameterOn f U c p} = Prod.snd '' S := by
    ext p
    simp only [mem_ofPred_eq, isRegularParameterOn_iff, mem_image, Prod.exists, S]
    push Not
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, p, hx, rfl⟩, fun ⟨x, q, hx, hp⟩ ↦ ⟨x, hp ▸ hx⟩⟩
  rw [heq]
  refine measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof S) ?_
  rintro ⟨x, p⟩ ⟨hxU, hxc, _⟩
  obtain ⟨Q, hQ, hnull⟩ := exists_nhds_measure_badParameters_eq_zero μ
    (hcont _ hxU hxc) (hFred _ hxU hxc) (htotal _ hxU hxc) hxc (hk _ hxU hxc)
  refine ⟨Q ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hQ) self_mem_nhdsWithin,
    measure_mono_null ?_ hnull⟩
  rintro _ ⟨⟨y, q⟩, hyQ, rfl⟩
  exact fun h ↦ hyQ.2.2.2 (isRegularParameterOn_iff.1 h y hyQ.1 hyQ.2.2.1)

end Haar

/-- Regular parameters on `U` form a residual set, also for Banach parameter spaces. -/
theorem residual_isRegularParameterOn_of_fredholm [SecondCountableTopology (X × P)]
    {f : X × P → Y} {U : Set (X × P)} {c : Y} {k : ℕ∞ω}
    (hcont : ∀ z ∈ U, f z = c → ContDiffAt ℝ k f z)
    (hFred : ∀ z ∈ U, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (htotal : ∀ z ∈ U, f z = c → Surjective (fderiv ℝ f z))
    (hk : ∀ z ∈ U, f z = c →
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ p in residual P, IsRegularParameterOn f U c p := by
  let S := {z : X × P | z ∈ U ∧ f z = c}
  have hlocal := fun z : S ↦ exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (⟨z.1, z.2.2⟩ : {z | f z = c}) (hcont z z.2.1 z.2.2)
    (hFred z z.2.1 z.2.2) (htotal z z.2.1 z.2.2) (hk z z.2.1 z.2.2)
  choose! Q hQ B hB hbad using hlocal
  let incl : S → {z | f z = c} := fun z ↦ ⟨z.1, z.2.2⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  obtain ⟨t, -, ht, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := (univ : Set S)) (f := fun z : S ↦ incl ⁻¹' Q z)
    (fun z _ ↦ nhdsWithin_le_nhds (hincl.continuousAt.preimage_mem_nhds (hQ z)))
  have hsub : {p | ¬ IsRegularParameterOn f U c p} ⊆ ⋃ z ∈ t, B z := by
    intro p hp
    rw [mem_ofPred_eq, isRegularParameterOn_iff] at hp
    push Not at hp
    obtain ⟨x, hxU, hxc, hxbad⟩ := hp
    let w : S := ⟨(x, p), hxU, hxc⟩
    obtain ⟨z, hz, hw⟩ := mem_iUnion₂.1 (hcover (mem_univ w))
    exact mem_iUnion₂.2 ⟨z, hz, hbad z (incl w) hw hxbad⟩
  have hmeagre := IsMeagre.mono hsub (isMeagre_biUnion ht fun z _ ↦ (hB z).isMeagre)
  change {p | IsRegularParameterOn f U c p} ∈ residual P
  simpa only [IsMeagre, Set.compl_ofPred, Classical.not_not] using hmeagre

section ConstantIndex

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  (μ : Measure P) [IsAddHaarMeasure μ]

/-- **Parametric transversality.** For a `C^k` family of Banach-space equations, assume that
along the level the total derivative is onto and the state derivative is Fredholm of index `i`.
If `k > max i 0`, the regular parameters form a residual and Haar-conull set. -/
theorem parametricTransversality [SecondCountableTopology (X × P)]
    {f : X × P → Y} {c : Y} {k : ℕ∞ω} {i : ℤ} (hcont : ContDiff ℝ k f)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = i)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (hk : (i.toNat + 1 : ℕ) ≤ k) :
    (∀ᵐ p ∂μ, IsRegularParameter f c p) ∧ (∀ᶠ p in residual P, IsRegularParameter f c p) := by
  have horder z (hz : f z = c) :
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤ k := by
    rwa [(hFred z hz).2]
  refine ⟨?_, TauCeti.mem_residual_setOf_isRegularParameter (fun _ _ ↦ hcont.contDiffAt)
    (fun z hz ↦ (hFred z hz).1) htotal horder⟩
  simpa only [isRegularParameterOn_univ] using ae_isRegularParameterOn_of_fredholm
    (U := univ) μ (fun _ _ _ ↦ hcont.contDiffAt) (fun z _ hz ↦ (hFred z hz).1)
    (fun z _ ↦ htotal z) (fun z _ ↦ horder z)

end ConstantIndex

omit [NormedSpace ℝ P] in
/-- In a Banach parameter space the parameters regular for every member of a countable family
of residual regularity conditions form a dense residual set. The predicates may describe
equations with different state spaces, targets, levels and indices. -/
theorem dense_residual_forall {ι : Type*} [Countable ι] {regular : ι → P → Prop}
    (h : ∀ j, ∀ᶠ p in residual P, regular j p) :
    (∀ᶠ p in residual P, ∀ j, regular j p) ∧ Dense {p | ∀ j, regular j p} := by
  have hall := eventually_countable_forall.2 h
  exact ⟨hall, dense_of_mem_residual hall⟩

omit [NormedSpace ℝ P] in
/-- Countably many almost-everywhere and residual regularity conditions hold simultaneously
almost everywhere and on a dense residual set. -/
theorem ae_and_dense_residual_forall {ι : Type*} [Countable ι] [MeasurableSpace P]
    {μ : Measure P} {regular : ι → P → Prop}
    (h : ∀ j, (∀ᵐ p ∂μ, regular j p) ∧ (∀ᶠ p in residual P, regular j p)) :
    (∀ᵐ p ∂μ, ∀ j, regular j p) ∧
      (∀ᶠ p in residual P, ∀ j, regular j p) ∧ Dense {p | ∀ j, regular j p} :=
  ⟨eventually_countable_forall.2 (fun j ↦ (h j).1), dense_residual_forall (fun j ↦ (h j).2)⟩

end JainFirst
