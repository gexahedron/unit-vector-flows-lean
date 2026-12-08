module

public import JainFirst.Unconditional.ContinuationBubbles.NativeBubblePayload
public import JainFirst.Unconditional.ContinuationBubbles.FrozenAreaGap
public import JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.Disc

/-! A positive native area charge applies to every possible confined
descendant over an exact frozen root. It is obtained before selecting
any payload, not by taking the least area of a selected finite family
of curves. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

local notation "R2" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ,ℂ)

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {p : R2} {lower upper : Set M}

/-- Confinement is a condition on the complete physical curve, not only
on its marked value or a chosen portion of its area. -/
def NativeFrozenBubblePayload.Confined (K : Set M) :
    NativeFrozenBubblePayload D p lower upper → Prop
  | .sphere s _ _ => ∀ z, s.val z ∈ K
  | .disc _ _ d _ _ => MapsTo d.val closedDisc K

/-- A genuine model for a closed original frozen label. In the cylindrical
case the carrier itself need not be compact. Its closed image is not
replaced by another Lagrangian in a wider ambient space. -/
def FrozenPayloadClosedBrane (hf : form.IsNondegenerate) (B : Set M) : Prop :=
  ∃ (L : BraneData I M) (hM : IsManifold L.model ∞ L.carrier),
    L.model.Boundaryless ∧ (letI := hM; hf.IsLagrangianEmbedding L.model L.embedding) ∧
    IsClosed L.support ∧ L.support = B

section Gaps

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The confined sphere gap at the exact frozen continuation structure is
a gap for the actual sphere payload, including its point at infinity. -/
theorem exists_frozen_native_sphere_payload_gap
    (D : ContinuationData form) (p : R2) {e : M → Y}
    (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,Y) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ η > 0, ∀ s : HolomorphicSphere (D.complexStructure.freezeSmooth p),
      (∀ z, s.val z ∈ K) → (∃ x y, s.val x ≠ s.val y) → η ≤ s.area form := by
  obtain ⟨η,hη,hGap⟩ := exists_continuation_frozen_plane_area_gap D p he heS hK
  refine ⟨η,hη,fun s hsK hNC ↦ ?_⟩
  have hc : ContMDiff Ic Ic 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hNC' : ¬ ∃ x, EqOn (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) (fun _ ↦ x) univ := by
    rintro ⟨x,hx⟩
    have heq : ∀ z, s.val z = x := fun z ↦ OnePoint.denseRange_coe.induction_on z
      (isClosed_singleton.preimage s.property.1.continuous) (fun z ↦ hx (mem_univ z))
    obtain ⟨y,z,hyz⟩ := hNC
    exact hyz ((heq y).trans (heq z).symm)
  exact hGap ((s.property.1.of_le (by simp)).comp hc)
    s.property.2 (StripCompactness.integrable_sphere_areaDensity s) (fun z ↦ hsK z) hNC'

/-- The actual disc payload has its confined gap on the native frozen
brane. The confined disc-gap theorem already identifies its area with
the same half-plane area under the exact Cayley coordinate. -/
theorem exists_frozen_native_disc_payload_gap
    (D : ContinuationData form) (p : R2) (hf : form.IsNondegenerate)
    {e : M → Y} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,Y) ∞ e)
    {K B : Set M} (hK : IsCompact K) (hB : FrozenPayloadClosedBrane hf B) :
    ∃ η > 0, ∀ d : HolomorphicDisc I B (D.complexStructure.freezeSmooth p),
      MapsTo d.val closedDisc K → d.val.Nonconstant → η ≤ d.val.area form := by
  obtain ⟨L,hM,hBL,hLag,hClosed,hSupport⟩ := hB
  let _ := hM
  let _ := hBL
  have hc : IsClosed (range L.embedding) := hClosed
  obtain ⟨η,hη,hGap⟩ := CrossBlock.Confined.exists_pos_disc_area_gap_confined
    (continuation_frozen_tame D p) hLag hc he heS hK
  refine ⟨η,hη,fun d hdK hNC ↦ hGap (d.val.smooth.of_le (by simp)) d.property ?_ hdK ?_⟩
  · intro z hz
    change d.val z ∈ L.support
    rw [hSupport]
    exact d.val.boundary hz
  · rintro ⟨x,hx⟩
    obtain ⟨y,z,hyz⟩ := hNC
    exact hyz ((hx y.2).trans (hx z.2).symm)

/-- A single positive number works for every possible genuine confined
bubble over one literal attaching point and frozen native label. A
disc gap is used only when that same point lies on its physical edge. -/
theorem exists_frozen_payload_area_gap
    (D : ContinuationData form) (p : R2) (hf : form.IsNondegenerate)
    {e : M → Y} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,Y) ∞ e)
    {K lower upper : Set M} (hK : IsCompact K)
    (hB : ∀ top : Bool, p.2 = (if top then 1 else 0) →
      FrozenPayloadClosedBrane hf (if top then upper else lower)) :
    ∃ η > 0, ∀ b : NativeFrozenBubblePayload D p lower upper,
      b.Confined K → η ≤ b.area := by
  obtain ⟨a,ha,hSphere⟩ := exists_frozen_native_sphere_payload_gap D p he heS hK
  have hDisc (top : Bool) : ∃ ε > 0,
      p.2 = (if top then 1 else 0) →
      ∀ d : HolomorphicDisc I (if top then upper else lower) (D.complexStructure.freezeSmooth p),
        MapsTo d.val closedDisc K → d.val.Nonconstant → ε ≤ d.val.area form := by
    by_cases h : p.2 = (if top then 1 else 0)
    · obtain ⟨g,hg,hGap⟩ := exists_frozen_native_disc_payload_gap D p hf he heS hK (hB top h)
      exact ⟨g,hg,fun _ ↦ hGap⟩
    · exact ⟨1,one_pos,fun h' ↦ (h h').elim⟩
  obtain ⟨l,hl,hLower⟩ := hDisc false
  obtain ⟨r,hr,hUpper⟩ := hDisc true
  refine ⟨min a (min l r),lt_min ha (lt_min hl hr),?_⟩
  intro b hb
  cases b with
  | sphere s hn _ =>
    exact (min_le_left _ _).trans (hSphere s hb hn)
  | disc top hp d hn _ =>
    cases top
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hLower hp d hb hn)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hUpper hp d hb hn)

/-- A positive threshold simultaneously serves every actual root of the
finite ordered sequence and every possible future nonconstant payload
at each root. The finiteness here is of roots, not of candidate curves. -/
theorem exists_common_frozen_payload_area_gap
    {ιν : Type} [Fintype ιν]
    (D : ιν → ContinuationData form) (p : ιν → R2) (hf : form.IsNondegenerate)
    {e : M → Y} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,Y) ∞ e)
    (K lower upper : ιν → Set M) (hK : ∀ i, IsCompact (K i))
    (hB : ∀ i (top : Bool), (p i).2 = (if top then 1 else 0) →
      FrozenPayloadClosedBrane hf (if top then upper i else lower i)) :
    ∃ η > 0, ∀ i (b : NativeFrozenBubblePayload (D i) (p i) (lower i) (upper i)),
      b.Confined (K i) → η ≤ b.area := by
  classical
  have h (i : ιν) :=
    exists_frozen_payload_area_gap (D i) (p i) hf he heS (hK i) (hB i)
  choose a ha hArea using h
  by_cases hNon : (Finset.univ : Finset ιν).Nonempty
  · exact ⟨Finset.univ.inf' hNon a,(Finset.lt_inf'_iff hNon).2 (fun i _ ↦ ha i),
      fun i b hb ↦ (Finset.inf'_le a (Finset.mem_univ i)).trans (hArea i b hb)⟩
  · exact ⟨1,one_pos,fun i ↦ (hNon ⟨i,Finset.mem_univ i⟩).elim⟩

end Gaps

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_frozen_native_sphere_payload_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_frozen_native_sphere_payload_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_frozen_native_disc_payload_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_frozen_native_disc_payload_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_frozen_payload_area_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_frozen_payload_area_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_frozen_payload_area_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_frozen_payload_area_gap
