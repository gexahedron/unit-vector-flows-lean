module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Central
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
public import Mathlib.Topology.Sequences

/-!
# Finiteness in the original native continuation fibre

The regularity witness retains its original weighted chart, represented
state, fixed parameter, full chords and physical map. Its actual state
derivative is compared with the caller's original index on that same
witness. At index zero, the generic Fredholm isolation theorem and the
existing native zero homeomorphism isolate the original continuation strip.

Full compactified-map subsequential convergence of the entire original
index-zero subtype then proves finiteness. This convergence input is an
intermediate consumer conclusion: the selected application must assemble
it from the original single-level and unbroken-convergence producers.
It is not a finite sample, an energy truncation, or a translation quotient.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance nativeFinitenessExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- Every clause of the original regularity witness, together with the
index of its identical fixed-parameter derivative. The appended index
is the caller's original index; no independently selected operator is used. -/
def RetainedNativeIndexAt
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (c : Λ)
    (u : ContinuationStrip (family.data c) lower upper input output) (k : ℤ) : Prop :=
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
    ∃ x : StripW1p δ C.planes 4,
      (x, c) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = u.map ∧
      C.sectionMap (x, c) = 0 ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).IsFredholm ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).index = C.stateLinearization.index ∧
      Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x) ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x).index = k

variable {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {c : Λ}

/-- The actual index-zero state is isolated among every native solution
with the same parameter, full ends and boundary tracks, in the original
compactified-map topology. -/
theorem exists_native_isolating_neighborhood
    (u : ContinuationStrip (family.data c) lower upper input output)
    (hWitness : RetainedNativeIndexAt (Z := Z) family δ lower upper
      lowerBrane upperBrane input output c u 0) :
    ∃ U : Set C(Square, M), IsOpen U ∧ u.map ∈ U ∧
      ∀ v : ContinuationStrip (family.data c) lower upper input output,
        v.map ∈ U → v = u := by
  obtain ⟨C, x, hDom, hCore, hMap, hZero, hFred, _hCentreIndex, hSurj, hIndex⟩ := hWitness
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  let f : StripW1p δ C.planes 4 → StripLp (E := E) 4 :=
    fun y ↦ C.sectionMap (y, c)
  have hxRegion : x ∈ C.tube.region := C.tube.core_subset_region hCore
  have hSmooth : ContDiffOn ℝ ∞ f C.tube.region :=
    C.section_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun y hy ↦ ⟨hy, mem_univ c⟩)
  have hFD : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hSmooth.differentiableOn (by simp) x hxRegion).differentiableAt
      (C.tube.region_isOpen.mem_nhds hxRegion)).hasFDerivAt
  have hAcc : ¬ AccPt x (𝓟 {y : StripW1p δ C.planes 4 | f y = 0}) :=
    not_accPt_levelSet_of_index_eq_zero hFD
      (LinearMap.range_eq_top.mpr hSurj) hFred.finite_ker hIndex
  let Zeros := {y : StripW1p δ C.planes 4 // f y = 0}
  let zx : Zeros := ⟨x, hZero⟩
  have hOpenSingleton : IsOpen ({zx} : Set Zeros) := by
    apply (isOpen_singleton_iff_punctured_nhds _).mpr
    apply (nhds_ne_subtype_eq_bot_iff
      (S := {y : StripW1p δ C.planes 4 | f y = 0}) (x := zx)).mpr
    exact not_neBot.mp hAcc
  obtain ⟨N, hN, hNZ⟩ := isOpen_induced_iff.mp hOpenSingleton
  have hxN : x ∈ N := by
    have h : zx ∈ (Subtype.val ⁻¹' N : Set Zeros) :=
      hNZ.symm ▸ (mem_singleton zx)
    exact h
  have hOnly (y : StripW1p δ C.planes 4) (hy : y ∈ N) (hyZero : f y = 0) : y = x := by
    let zy : Zeros := ⟨y, hyZero⟩
    have h : zy ∈ ({zx} : Set Zeros) :=
      hNZ ▸ (show zy ∈ (Subtype.val ⁻¹' N : Set Zeros) from hy)
    exact congrArg Subtype.val (mem_singleton_iff.mp h)
  let A := {q : StripW1p δ C.planes 4 × Λ // q ∈ C.stateDomain ∧ C.sectionMap q = 0}
  let B := {q : Λ × C(Square, M) // q ∈ C.nativeDomain ∧
    ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2}
  let e : A ≃ₜ B := C.zeroHomeomorph
  let xn : A := ⟨(x, c), hDom, hZero⟩
  let un : B := e xn
  have hUn : un.val = (c, u.map) :=
    (C.zeroHomeomorph_readout xn).trans (Prod.ext rfl hMap)
  let V : Set B := (fun q ↦ (e.symm q).val.1) ⁻¹' N
  have hV : IsOpen V := hN.preimage
    (continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous))
  have hUnV : un ∈ V := by
    change (e.symm (e xn)).val.1 ∈ N
    rw [Homeomorph.symm_apply_apply]
    exact hxN
  obtain ⟨T, hT, hTV⟩ := isOpen_induced_iff.mp hV
  have hUnT : un.val ∈ T := by
    have h : un ∈ (Subtype.val ⁻¹' T : Set B) := hTV.symm ▸ hUnV
    exact h
  let U : Set C(Square, M) := (fun q ↦ (c, q)) ⁻¹' (T ∩ C.nativeDomain)
  have hU : IsOpen U :=
    (hT.inter C.nativeDomain_open).preimage (continuous_const.prodMk continuous_id)
  have huU : u.map ∈ U := by
    change (c, u.map) ∈ T ∩ C.nativeDomain
    rw [← hUn]
    exact ⟨hUnT, un.property.1⟩
  refine ⟨U, hU, huU, fun v hv ↦ ?_⟩
  have hv' : (c, v.map) ∈ T ∧ (c, v.map) ∈ C.nativeDomain := hv
  let vn : B := ⟨(c, v.map), hv'.2, ⟨v, rfl⟩⟩
  have hVnT : vn ∈ (Subtype.val ⁻¹' T : Set B) := hv'.1
  have hVnV : vn ∈ V := hTV ▸ hVnT
  let yn := e.symm vn
  have heq : C.zeroHomeomorph yn = vn := e.apply_symm_apply vn
  have hRead := C.zeroHomeomorph_readout yn
  rw [heq] at hRead
  have hPar : yn.val.2 = c := (congrArg Prod.fst hRead).symm
  have hyZero : f yn.val.1 = 0 := by
    change C.sectionMap (yn.val.1, c) = 0
    rw [← hPar]
    exact yn.property.2
  have hyEq : yn.val.1 = x := hOnly yn.val.1 hVnV hyZero
  have hMaps : v.map = u.map :=
    (congrArg Prod.snd hRead).trans ((congrArg C.tube.map hyEq).trans hMap)
  exact JainFirst.Unconditional.ContinuationLimitUniqueness.continuation_eq_of_map_eq v u hMaps

/-- Full sequential compactness, with an actual original index-zero
witness at every possible limit, makes the complete original fibre finite.
The supplied sequence and its strictly increasing subsequence retain their
native maps; no energy cutoff or smaller carrier is introduced. -/
theorem finite_native_indexZero_fibre
    (index : ContinuationStrip (family.data c) lower upper input output → ℤ)
    (hWitness : ∀ u, index u = 0 →
      RetainedNativeIndexAt (Z := Z) family δ lower upper
        lowerBrane upperBrane input output c u (index u))
    (hSubseq : ∀ w : ℕ →
        {u : ContinuationStrip (family.data c) lower upper input output // index u = 0},
      ∃ v : {u : ContinuationStrip (family.data c) lower upper input output // index u = 0},
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n ↦ (w (φ n)).val.map) atTop (𝓝 v.val.map)) :
    Finite {u : ContinuationStrip (family.data c) lower upper input output // index u = 0} := by
  classical
  by_contra hFinite
  let : Infinite
      {u : ContinuationStrip (family.data c) lower upper input output // index u = 0} :=
    not_finite_iff_infinite.mp hFinite
  let f : ℕ ↪
      {u : ContinuationStrip (family.data c) lower upper input output // index u = 0} :=
    Infinite.natEmbedding _
  obtain ⟨v, φ, hφ, hConverges⟩ := hSubseq f
  have hZeroWitness := hWitness v.val v.property
  rw [v.property] at hZeroWitness
  obtain ⟨U, hU, hvU, hIsolate⟩ :=
    exists_native_isolating_neighborhood v.val hZeroWitness
  have hEventually : ∀ᶠ n in atTop, f (φ n) = v := by
    filter_upwards [hConverges.eventually (hU.mem_nhds hvU)] with n hn
    exact Subtype.ext (hIsolate (f (φ n)).val hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  have he : f (φ N) = f (φ (N + 1)) :=
    (hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm
  exact (Nat.ne_of_lt (hφ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Unconditional.HomotopyCompositionPreglue
