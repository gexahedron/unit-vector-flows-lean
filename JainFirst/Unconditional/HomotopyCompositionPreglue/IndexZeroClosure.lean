module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness
public import JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import all TauCeti.Analysis.Fredholm.LevelSet.Basic

/-!
# Index zero at the same native full-map limit

This is an uncompiled source proposal. One retained regularity/index witness at
the proposed native limit gives one complemented-kernel level-set chart. If its
index is nonzero, no point in that chart's open native source is isolated.
An approaching index-zero native strip is isolated among the whole original
native fibre, which contradicts that chart. No comparison of independently
selected derivatives or preservation-of-index hypothesis is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationLocalFullness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

local instance nativeIndexZeroClosureExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {c : Λ}

/-- Full-map convergence to this same native strip preserves the zero locus
of the original index, when its actual regularity/index attachment is supplied
for every native strip. The one chart at `v` controls the whole neighbourhood;
the witnesses used to isolate the approximants are never compared with it. -/
theorem native_index_zero_of_fullMap_tendsto_retained
    (index : ContinuationStrip (family.data c) lower upper input output → ℤ)
    (hWitness : ∀ u,
      RetainedNativeIndexAt (Z := Z) family δ lower upper
        lowerBrane upperBrane input output c u (index u))
    (w : ℕ → ContinuationStrip (family.data c) lower upper input output)
    (hw : ∀ n, index (w n) = 0)
    (v : ContinuationStrip (family.data c) lower upper input output)
    (hConverges : Tendsto (fun n ↦ (w n).map) atTop (𝓝 v.map)) :
    index v = 0 := by
  classical
  by_contra hvIndex
  -- Retain ONE chart/state/actual derivative from the witness for this v.
  obtain ⟨C, x, hDomain, hCore, hMap, hZero, hFred,
    _hCentreIndex, hSurj, hIndex⟩ := hWitness v
  let State := StripW1p δ C.planes 4
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  let f : State → StripLp (E := E) 4 := fun y ↦ C.sectionMap (y, c)
  let D : State →L[ℝ] StripLp (E := E) 4 := fderiv ℝ f x
  change D.IsFredholm at hFred
  change Surjective D at hSurj
  change D.index = index v at hIndex
  have hDNonzero : D.index ≠ 0 := by
    intro h
    exact hvIndex (hIndex.symm.trans h)
  have hPositiveKernel : 0 < Module.finrank ℝ D.ker := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hDNonzero ?_
    simpa only [Nat.cast_zero] using
      (ContinuousLinearMap.finrank_ker_eq_iff_index_eq (n := 0) D hSurj).1 h0
  let : Nontrivial D.ker := Module.nontrivial_of_finrank_pos hPositiveKernel
  have hxRegion : x ∈ C.tube.region := C.tube.core_subset_region hCore
  have hSmooth : ContDiffOn ℝ ∞ f C.tube.region :=
    C.section_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun y hy ↦ ⟨hy, mem_univ c⟩)
  have hStrict : HasStrictFDerivAt f D x :=
    (hSmooth.contDiffAt (C.tube.region_isOpen.mem_nhds hxRegion)).hasStrictFDerivAt_fderiv
      (by simp)
  have hRange : D.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let hComplement := hFred.closedComplemented_ker
  let chart : OpenPartialHomeomorph (FixedStateZeros C c) D.ker :=
    levelSetChart hStrict hRange hComplement hZero
  -- The open fixed-parameter restriction preserves the full physical map.
  -- No stateDomain⊆region assertion is used: only x∈core supplied hStrict.
  let B := FixedRegionalZeros C c
  let b₀ : B := ⟨⟨x, hZero⟩, hDomain⟩
  let lift : B → FixedStateZeros C c := Subtype.val
  let physical : B → NativeFibre family c lower upper input output :=
    fun b ↦ (fixedParameterZeroHomeomorph C c b).val
  have hLift : IsOpenEmbedding lift :=
    (fixedRegionalZeros_isOpen C c).isOpenEmbedding_subtypeVal
  have hPhysical : IsOpenEmbedding physical :=
    (fixedRegionalNative_isOpen C c).isOpenEmbedding_subtypeVal.comp
      (fixedParameterZeroHomeomorph C c).isOpenEmbedding
  let mv : NativeFibre family c lower upper input output := ⟨v.map, ⟨v, rfl⟩⟩
  let mw : ℕ → NativeFibre family c lower upper input output :=
    fun n ↦ ⟨(w n).map, ⟨w n, rfl⟩⟩
  have hPhysical₀ : physical b₀ = mv :=
    Subtype.ext ((fixedParameterZeroHomeomorph_readout C c b₀).trans hMap)
  let : Nonempty B := ⟨b₀⟩
  let L := hLift.toOpenPartialHomeomorph lift
  let P := hPhysical.toOpenPartialHomeomorph physical
  let e : OpenPartialHomeomorph (NativeFibre family c lower upper input output) D.ker :=
    P.symm.trans (L.trans chart)
  have hLs (b : B) : b ∈ L.source := by simp [L]
  have hPs (b : B) : b ∈ P.source := by simp [P]
  have hL (b : B) : L b = lift b := by simp [L]
  have hP (b : B) : P b = physical b := by simp [P]
  have hInSource : mv ∈ e.source := by
    have hmem : physical b₀ ∈ e.source := by
      rw [← hP]
      change P b₀ ∈ P.target ∧ P.symm (P b₀) ∈ (L.trans chart).source
      rw [P.left_inv (hPs b₀)]
      refine ⟨P.map_source (hPs b₀), hLs b₀, ?_⟩
      change L b₀ ∈ chart.source
      rw [hL]
      exact mem_levelSetChart_source hStrict hRange hComplement hZero
    exact hPhysical₀ ▸ hmem
  have hNativeConverges : Tendsto mw atTop (𝓝 mv) :=
    tendsto_subtype_rng.mpr hConverges
  have hEventually : ∀ᶠ n in atTop, mw n ∈ e.source :=
    hNativeConverges.eventually (e.open_source.mem_nhds hInSource)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  have hNSource : mw N ∈ e.source := hN N le_rfl
  -- This approximant is isolated in the FULL original native fibre.
  have hZeroWitness := hWitness (w N)
  rw [hw N] at hZeroWitness
  obtain ⟨U, hU, hwU, hOnly⟩ :=
    exists_native_isolating_neighborhood (w N) hZeroWitness
  have hPreimage :
      (Subtype.val ⁻¹' U : Set (NativeFibre family c lower upper input output)) =
        {mw N} := by
    ext m
    constructor
    · intro hm
      obtain ⟨u, hu⟩ := m.property
      have huU : u.map ∈ U := by rw [hu]; exact hm
      have huEq : u = w N := hOnly u huU
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      change m.val = (w N).map
      rw [← hu, huEq]
    · intro hm
      have hEq : m = mw N := mem_singleton_iff.mp hm
      subst m
      exact hwU
  have hSingleton : IsOpen ({mw N} : Set (NativeFibre family c lower upper input output)) := by
    rw [← hPreimage]
    exact hU.preimage continuous_subtype_val
  have hCoordinateSingleton : IsOpen ({e (mw N)} : Set D.ker) := by
    simpa only [image_singleton] using
      e.isOpen_image_of_subset_source hSingleton (singleton_subset_iff.mpr hNSource)
  have hNoIsolated : NeBot (𝓝[≠] (e (mw N))) :=
    Module.punctured_nhds_neBot ℝ D.ker (e (mw N))
  exact hNoIsolated.ne
    ((isOpen_singleton_iff_punctured_nhds (e (mw N))).mp hCoordinateSingleton)

end JainFirst.Unconditional.HomotopyCompositionPreglue
