module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Countably many original joint zero charts at positive neck

The local input is a homeomorphism from zeros of the supplied section on
an open subset of `(State × ℝ) × Parameter` to an open native neighborhood.
It retains the physical map, the geometric parameter and the perturbation
parameter separately. No Fredholm or regularity property is required for
the topological extraction.

The positive-neck restriction changes only the domains. The section,
physical readout, state space and its topology are unchanged. Second
countability of the original positive native carrier then selects a
countable subfamily of these same charts. A countable atlas is a conclusion,
not an input. Existence of the local native zero homeomorphisms remains
the separately stated local-section prerequisite.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

set_option autoImplicit false

section ChartDefinitions

variable {Native Parameter Maps State Target : Type*}
  [TopologicalSpace Native] [TopologicalSpace Parameter]
  [TopologicalSpace State] [Zero Target]

/-- Positive geometric parameters in the original native topology. -/
abbrev PositiveNativeCarrier (nativeTime : Native → ℝ) :=
  {z : Native // 0 < nativeTime z}

/-- The local joint chart supplied by the relative section construction.
The homeomorphism retains all three native observations, including the
geometric parameter. Its source is the original state crossed with the
geometric line and the original relative parameter space. -/
structure JointZeroChart (nativeTime : Native → ℝ)
    (nativeParameter : Native → Parameter) (nativeMap : Native → Maps) where
  sectionMap : (State × ℝ) × Parameter → Target
  physicalMap : (State × ℝ) × Parameter → Maps
  sourceDomain : Set ((State × ℝ) × Parameter)
  nativeDomain : Set Native
  sourceDomain_open : IsOpen sourceDomain
  nativeDomain_open : IsOpen nativeDomain
  zeroHomeomorph :
    {q : (State × ℝ) × Parameter // q ∈ sourceDomain ∧ sectionMap q = 0} ≃ₜ
      {z : Native // z ∈ nativeDomain}
  time_readout : ∀ q, nativeTime (zeroHomeomorph q).val = q.val.1.2
  parameter_readout : ∀ q, nativeParameter (zeroHomeomorph q).val = q.val.2
  map_readout : ∀ q, nativeMap (zeroHomeomorph q).val = physicalMap q.val

namespace JointZeroChart

variable {nativeTime : Native → ℝ} {nativeParameter : Native → Parameter}
  {nativeMap : Native → Maps}
  (C : JointZeroChart (State := State) (Target := Target)
    nativeTime nativeParameter nativeMap)

/-- The original open source domain restricted only by positive neck. -/
def positiveSourceDomain : Set ((State × ℝ) × Parameter) :=
  C.sourceDomain ∩ {q | 0 < q.1.2}

/-- The same native chart neighborhood in the positive native carrier. -/
def positiveNativeDomain : Set (PositiveNativeCarrier nativeTime) :=
  Subtype.val ⁻¹' C.nativeDomain

theorem positiveSourceDomain_open : IsOpen C.positiveSourceDomain :=
  C.sourceDomain_open.inter
    (isOpen_Ioi.preimage (continuous_snd.comp continuous_fst))

theorem positiveNativeDomain_open : IsOpen C.positiveNativeDomain :=
  C.nativeDomain_open.preimage continuous_subtype_val

/-- Positivity is an open restriction in the full native carrier whenever
its original geometric-parameter projection is continuous. -/
theorem nativeDomain_positive_open (hTime : Continuous nativeTime) :
    IsOpen (C.nativeDomain ∩ {z | 0 < nativeTime z}) :=
  C.nativeDomain_open.inter (isOpen_Ioi.preimage hTime)

/-- Zeros of the identical section on its positive-neck open domain. -/
abbrev PositiveSourceZero :=
  {q : (State × ℝ) × Parameter // q ∈ C.positiveSourceDomain ∧ C.sectionMap q = 0}

/-- The original zero homeomorphism restricted by its literal geometric
coordinate. No chart, section, norm or physical readout is selected anew. -/
def positiveHomeomorph :
    C.PositiveSourceZero ≃ₜ
      {z : PositiveNativeCarrier nativeTime // z ∈ C.positiveNativeDomain} := by
  let toOriginal : C.PositiveSourceZero →
      {q : (State × ℝ) × Parameter // q ∈ C.sourceDomain ∧ C.sectionMap q = 0} :=
    fun q ↦ ⟨q.val, q.property.1.1, q.property.2⟩
  let toOriginalNative :
      {z : PositiveNativeCarrier nativeTime // z ∈ C.positiveNativeDomain} →
      {z : Native // z ∈ C.nativeDomain} :=
    fun z ↦ ⟨z.val.val, z.property⟩
  let f : C.PositiveSourceZero →
      {z : PositiveNativeCarrier nativeTime // z ∈ C.positiveNativeDomain} :=
    fun q ↦ ⟨⟨(C.zeroHomeomorph (toOriginal q)).val, by
      rw [C.time_readout]
      exact q.property.1.2⟩, (C.zeroHomeomorph (toOriginal q)).property⟩
  let g : {z : PositiveNativeCarrier nativeTime // z ∈ C.positiveNativeDomain} →
      C.PositiveSourceZero := fun z ↦
    let q := C.zeroHomeomorph.symm (toOriginalNative z)
    ⟨q.val, ⟨q.property.1, by
      change 0 < q.val.1.2
      rw [← C.time_readout q]
      change 0 < nativeTime
        (C.zeroHomeomorph (C.zeroHomeomorph.symm (toOriginalNative z))).val
      rw [C.zeroHomeomorph.apply_symm_apply]
      exact z.val.property⟩, q.property.2⟩
  have hToOriginal : Continuous toOriginal := continuous_subtype_val.subtype_mk _
  have hToOriginalNative : Continuous toOriginalNative :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf : Continuous f :=
    ((continuous_subtype_val.comp
      (C.zeroHomeomorph.continuous.comp hToOriginal)).subtype_mk _).subtype_mk _
  have hg : Continuous g :=
    (continuous_subtype_val.comp
      (C.zeroHomeomorph.symm.continuous.comp hToOriginalNative)).subtype_mk _
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
  · intro q
    apply Subtype.ext
    change (C.zeroHomeomorph.symm (C.zeroHomeomorph (toOriginal q))).val = q.val
    exact congrArg Subtype.val (C.zeroHomeomorph.symm_apply_apply (toOriginal q))
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change (C.zeroHomeomorph (C.zeroHomeomorph.symm (toOriginalNative z))).val = z.val.val
    exact congrArg Subtype.val (C.zeroHomeomorph.apply_symm_apply (toOriginalNative z))

theorem positiveHomeomorph_time (q : C.PositiveSourceZero) :
    nativeTime (C.positiveHomeomorph q).val.val = q.val.1.2 :=
  C.time_readout ⟨q.val, q.property.1.1, q.property.2⟩

theorem positiveHomeomorph_parameter (q : C.PositiveSourceZero) :
    nativeParameter (C.positiveHomeomorph q).val.val = q.val.2 :=
  C.parameter_readout ⟨q.val, q.property.1.1, q.property.2⟩

theorem positiveHomeomorph_map (q : C.PositiveSourceZero) :
    nativeMap (C.positiveHomeomorph q).val.val = C.physicalMap q.val :=
  C.map_readout ⟨q.val, q.property.1.1, q.property.2⟩

/-- The restricted source represents every native point of the same
positive neighborhood, with all original observations exactly retained. -/
theorem exists_positiveSourceZero (z : PositiveNativeCarrier nativeTime)
    (hz : z ∈ C.positiveNativeDomain) :
    ∃ q : C.PositiveSourceZero,
      (C.positiveHomeomorph q).val = z ∧
      nativeTime z.val = q.val.1.2 ∧
      nativeParameter z.val = q.val.2 ∧
      nativeMap z.val = C.physicalMap q.val := by
  let q := C.positiveHomeomorph.symm ⟨z, hz⟩
  have hq : C.positiveHomeomorph q = ⟨z, hz⟩ :=
    C.positiveHomeomorph.apply_symm_apply ⟨z, hz⟩
  refine ⟨q, congrArg Subtype.val hq, ?_, ?_, ?_⟩
  · simpa only [hq] using C.positiveHomeomorph_time q
  · simpa only [hq] using C.positiveHomeomorph_parameter q
  · simpa only [hq] using C.positiveHomeomorph_map q

end JointZeroChart

end ChartDefinitions

section CountableCover

variable {Native Parameter Maps : Type*}
  [TopologicalSpace Native] [TopologicalSpace Parameter]
  (nativeTime : Native → ℝ) (nativeParameter : Native → Parameter)
  (nativeMap : Native → Maps)
  [SecondCountableTopology (PositiveNativeCarrier nativeTime)]
  {ι : Type*} (State Target : ι → Type*)
  [∀ j, TopologicalSpace (State j)] [∀ j, Zero (Target j)]
  (charts : ∀ j, JointZeroChart (State := State j) (Target := Target j)
    nativeTime nativeParameter nativeMap)

/-- An arbitrary family of original local charts covering the positive
native zeros has a countable subfamily covering those same zeros. No
chart at a nonpositive neck is required. The selected indices still
refer to the supplied charts and their unchanged state spaces. -/
theorem exists_countable_positiveChart_subcover
    (hCover : ∀ z, 0 < nativeTime z → ∃ j, z ∈ (charts j).nativeDomain) :
    ∃ J : Set ι, J.Countable ∧
      ∀ z, 0 < nativeTime z → ∃ j ∈ J, z ∈ (charts j).nativeDomain := by
  choose choice hChoice using
    (fun z : PositiveNativeCarrier nativeTime ↦ hCover z.val z.property)
  have hNeighborhood (z : PositiveNativeCarrier nativeTime) :
      (charts (choice z)).positiveNativeDomain ∈ 𝓝 z :=
    (charts (choice z)).positiveNativeDomain_open.mem_nhds (hChoice z)
  obtain ⟨T, hT, hAll⟩ := TopologicalSpace.countable_cover_nhds hNeighborhood
  refine ⟨choice '' T, hT.image choice, ?_⟩
  intro z hz
  let z' : PositiveNativeCarrier nativeTime := ⟨z, hz⟩
  have hzCover : z' ∈ ⋃ x ∈ T, (charts (choice x)).positiveNativeDomain := by
    simpa only [hAll] using (mem_univ z')
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzCover
  exact ⟨choice x, mem_image_of_mem choice hx, hzx⟩

/-- Countably many of the same original charts represent every positive
native zero by an actual zero of the unchanged section. The represented
state has exactly the original physical map, neck and relative parameter. -/
theorem exists_countable_positiveChart_zero_cover
    (hCover : ∀ z, 0 < nativeTime z → ∃ j, z ∈ (charts j).nativeDomain) :
    ∃ J : Set ι, J.Countable ∧
      ∀ z (hz : 0 < nativeTime z), ∃ j ∈ J,
        ∃ q : (charts j).PositiveSourceZero,
          ((charts j).positiveHomeomorph q).val =
            (⟨z, hz⟩ : PositiveNativeCarrier nativeTime) ∧
          nativeTime z = q.val.1.2 ∧
          nativeParameter z = q.val.2 ∧
          nativeMap z = (charts j).physicalMap q.val := by
  obtain ⟨J, hJ, hAll⟩ := exists_countable_positiveChart_subcover
    nativeTime nativeParameter nativeMap State Target charts hCover
  refine ⟨J, hJ, ?_⟩
  intro z hz
  obtain ⟨j, hj, hzj⟩ := hAll z hz
  exact ⟨j, hj, (charts j).exists_positiveSourceZero ⟨z, hz⟩ hzj⟩

end CountableCover

end JainFirst.Unconditional.RelativeHomotopyChartCover
