module

public import JainFirst.Native.StripQuotientChartAssembly
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A realized native quotient chart retaining its supplied slice

This is the actual assembly proof of `StripQuotientChartAssembly`, with
the constructor's literal slice retained in the public conclusion.
Heterogeneous equality records the dependent slice field together with
equality of the original underlying full-state section.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripSectionChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁) {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  (c : StripSectionChart A input output p δ)

local notation "State" => StripW1p δ c.planes p
local notation "Native" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Point" => (ℝ × ℝ)
local notation "Moduli" => NativeInterface.StripModuli input output
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- Assemble a realized native chart of the original section with
exactly the supplied dependent slice, actual orbit and state derivatives. -/
theorem exists_realized_stripChart_retaining_slice
    (slice : StripW1p δ c.planes p →L[ℝ] ℝ)
    {lower upper : BraneData I M} (hC : c.SectionRealized A input output lower upper)
    (u : Native) (r : {b : slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0} → Native)
    (hu : u ∈ range r)
    (hMap : ∀ b : {b : slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
      (r b).val.map = c.map b.val.val)
    (hQuotient : IsOpenEmbedding (fun b ↦ NativeInterface.V2.stripPoint A input output (r b)))
    (hOrbit : ∀ b ∈ c.region, c.sectionMap b = 0 →
      ∃ o : State, (o.val : Point → E × E × E) =ᵐ[ν]
        stripJet δ (fun w ↦ c.frame b w
          (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap (c.map b)) w (1, 0))) ∧
        slice o ≠ 0 ∧ (fderiv ℝ c.sectionMap b) o = 0)
    (hRegular : ∀ b ∈ c.region, c.sectionMap b = 0 →
      (fderiv ℝ c.sectionMap b).IsFredholm ∧ Surjective (fderiv ℝ c.sectionMap b)) :
    ∃ C : StripChart A input output p δ,
      C.toStripSectionChart = c ∧ HEq C.slice slice ∧
        C.Realized A input output lower upper ∧
          NativeInterface.V2.stripPoint A input output u ∈ C.quotientChart.target := by
  have hGeometry := hC
  unfold StripSectionChart.SectionRealized at hGeometry
  obtain ⟨_, _, _, _, hOpen, _, _, hSmooth, _⟩ := hGeometry
  let LocalSlice : Type := {b : slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0}
  let SliceZero : Type := {b : slice.ker // c.sectionMap b.val = 0}
  let includeSlice (b : LocalSlice) : SliceZero := ⟨b.val, b.property.2⟩
  have hInc : IsEmbedding includeSlice := by
    apply (IsEmbedding.of_comp_iff (f := includeSlice) (IsEmbedding.subtypeVal :
      IsEmbedding (Subtype.val : SliceZero → slice.ker))).mp
    exact IsEmbedding.subtypeVal
  have hRange : range includeSlice = {b : SliceZero | b.val.val ∈ c.region} := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property.1
    · intro hb
      exact ⟨⟨b.val, hb, b.property⟩, Subtype.ext rfl⟩
  have hOpenRange : IsOpen (range includeSlice) := by
    rw [hRange]
    exact hOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let hInclude : IsOpenEmbedding includeSlice := ⟨hInc, hOpenRange⟩
  obtain ⟨central, hCentral⟩ := hu
  let : Nonempty LocalSlice := ⟨central⟩
  let : Nonempty Moduli := ⟨NativeInterface.V2.stripPoint A input output u⟩
  let q (b : LocalSlice) : Moduli := NativeInterface.V2.stripPoint A input output (r b)
  let small : OpenPartialHomeomorph LocalSlice Moduli := hQuotient.toOpenPartialHomeomorph q
  let Q : OpenPartialHomeomorph SliceZero Moduli := small.lift_openEmbedding hInclude
  have hQsource : Q.source = {b : SliceZero | b.val.val ∈ c.region} := by
    change includeSlice '' small.source = _
    rw [show small.source = univ from rfl, image_univ, hRange]
  have hQapply (b : LocalSlice) : Q (includeSlice b) = q b :=
    (OpenPartialHomeomorph.lift_openEmbedding_apply small hInclude).trans
      (congrFun (hQuotient.toOpenPartialHomeomorph_apply q) b)
  have hQtarget : Q.target = range q := hQuotient.toOpenPartialHomeomorph_target q
  let LocalZero := {b : State // b ∈ c.region ∧ c.sectionMap b = 0}
  let orbit (b : LocalZero) := (hOrbit b.val b.property.1 b.property.2).choose
  let C : StripChart A input output p δ :=
    { toStripSectionChart := c
      slice := slice
      orbit := orbit
      represent := r
      quotientChart := Q }
  refine ⟨C, rfl, HEq.rfl, ?_, ?_⟩
  · unfold StripChart.Realized
    refine ⟨hC, hMap, hQsource, hQapply, ?_⟩
    intro b hb hz
    let L := fderiv ℝ c.sectionMap b
    let o := orbit ⟨b, hb, hz⟩
    obtain ⟨hRaw, hNonzero, hKer⟩ := (hOrbit b hb hz).choose_spec
    have hℓ : slice o ≠ 0 := hNonzero
    have hL : L o = 0 := hKer
    have hFD : HasFDerivAt c.sectionMap L b :=
      ((hSmooth b hb).contDiffAt (hOpen.mem_nhds hb)).differentiableAt (by simp) |>.hasFDerivAt
    have hNorm : slice ((slice o)⁻¹ • o) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓ]
    have hKernel : L ((slice o)⁻¹ • o) = 0 := by rw [map_smul, hL, smul_zero]
    obtain ⟨hFred, hSurj⟩ := hRegular b hb hz
    obtain ⟨hIndex, hSliced⟩ := JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
      L slice ((slice o)⁻¹ • o) hNorm hKernel hFred
    exact ⟨hRaw, hℓ, hFD, hSliced hSurj, hIndex⟩
  · change NativeInterface.V2.stripPoint A input output u ∈ Q.target
    rw [hQtarget]
    exact ⟨central, congrArg (NativeInterface.V2.stripPoint A input output) hCentral⟩

end JainFirst.NativeInterface.V2.StripSectionChart
