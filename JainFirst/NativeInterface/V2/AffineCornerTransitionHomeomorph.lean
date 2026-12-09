module

public import JainFirst.NativeInterface.V2.AffineCornerTransitionLimits
public import JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerTransitionLimits
import all JainFirst.NativeInterface.V2.AffineCornerReadback
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Sequences

/-!
On the common signed regularity region the two transitions are
smooth. Their exact positive round trips extend by positive density
to the nonnegative corners, giving the required relative-open
homeomorphism and the exact shared-corner values.
-/

open Filter Function Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.AffineChartPair

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (C : AffineChartPair O)

@[simp] theorem symm_symm : C.symm.symm = C := by
  cases C
  rfl

private def signedOverlap : Set C.SourceParameter :=
  {p | C.Regular p} ∩ C.transition ⁻¹' {q | C.symm.Regular q}

private theorem isOpen_signedOverlap : IsOpen C.signedOverlap :=
  C.contDiffOn_transition.continuousOn.isOpen_inter_preimage C.isOpen_regular C.symm.isOpen_regular

/-- The common regularity region on the source closed sewing cone. -/
def sourceOverlap : Set C.SourceParameter :=
  {p | ∀ e, 0 ≤ p.1 e} ∩ C.signedOverlap

theorem sourceOverlap_nonnegative : C.sourceOverlap ⊆ {p | ∀ e, 0 ≤ p.1 e} := inter_subset_left

theorem sourceOverlap_relOpen :
    IsOpen {p : {p : C.SourceParameter // ∀ e, 0 ≤ p.1 e} | p.val ∈ C.sourceOverlap} := by
  have hEq : {p : {p : C.SourceParameter // ∀ e, 0 ≤ p.1 e} | p.val ∈ C.sourceOverlap} =
      Subtype.val ⁻¹' C.signedOverlap := by
    ext p
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨p.property,h⟩⟩
  rw [hEq]
  exact continuous_subtype_val.isOpen_preimage _ C.isOpen_signedOverlap

theorem contDiffOn_transition_sourceOverlap : ContDiffOn ℝ ∞ C.transition C.sourceOverlap :=
  C.contDiffOn_transition.mono (fun _ hp ↦ hp.2.1)

private theorem transition_maps_and_inverse (p : C.SourceParameter) (hp : p ∈ C.sourceOverlap) :
    C.transition p ∈ C.symm.sourceOverlap ∧ C.symm.transition (C.transition p) = p := by
  let Pos : Set C.SourceParameter := {p | SewingPositive p}
  have hCl : p ∈ closure Pos := sewingNonnegative_mem_closure_positive p hp.1
  let : NeBot (𝓝[Pos] p) := mem_closure_iff_nhdsWithin_neBot.1 hCl
  have hReg : C.Regular p := hp.2.1
  have hReg' : C.symm.Regular (C.transition p) := hp.2.2
  have hC : ContinuousAt C.transition p :=
    C.contDiffOn_transition.continuousOn.continuousAt (C.isOpen_regular.mem_nhds hReg)
  have hD : ContinuousAt C.symm.transition (C.transition p) :=
    C.symm.contDiffOn_transition.continuousOn.continuousAt (C.symm.isOpen_regular.mem_nhds hReg')
  have hT : Tendsto C.transition (𝓝[Pos] p) (𝓝 (C.transition p)) :=
    hC.tendsto.mono_left nhdsWithin_le_nhds
  have hEvt :
      ∀ᶠ q in 𝓝[Pos] p, SewingPositive (C.transition q) ∧ C.symm.transition (C.transition q) = q := by
    have hG : ∀ᶠ q in 𝓝[Pos] p, q ∈ C.signedOverlap :=
      nhdsWithin_le_nhds (C.isOpen_signedOverlap.mem_nhds hp.2)
    filter_upwards [self_mem_nhdsWithin,hG] with q hq hqG
    obtain ⟨hpos,hPar⟩ := C.transition_positive_parent q hq hqG.1
    have he := C.symm_parentAtTargetArity_eq q (C.transition q) hPar.symm
    exact ⟨hpos,C.symm.transition_eq_of_parent_eq (C.transition q) q hpos hq he⟩
  have hI : C.symm.transition (C.transition p) = p := by
    have hLim := hD.tendsto.comp hT
    have hId : Tendsto (fun q : C.SourceParameter ↦ q) (𝓝[Pos] p) (𝓝 p) := nhdsWithin_le_nhds
    exact tendsto_nhds_unique hLim (hId.congr' (hEvt.mono fun _ h ↦ h.2.symm))
  have hNonnegative (e : Fin C.target.edges) : 0 ≤ (C.transition p).1 e := by
    have hE : Continuous (fun q : C.TargetParameter ↦ q.1 e) := (continuous_apply e).comp continuous_fst
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hE.continuousAt.tendsto.comp hT)
      (hEvt.mono fun _ h ↦ (h.1 e).le)
  refine ⟨⟨hNonnegative,hReg',?_⟩,hI⟩
  change C.Regular (C.symm.transition (C.transition p))
  rw [hI]
  exact hReg

/-- On the relative-open common region, the two actual signed
transitions give a homeomorphism, inverse on the whole closed cone. -/
def overlapHomeomorph : C.sourceOverlap ≃ₜ C.symm.sourceOverlap := by
  let F (p : C.sourceOverlap) : C.symm.sourceOverlap :=
    ⟨C.transition p.val,(C.transition_maps_and_inverse p.val p.property).1⟩
  let G (q : C.symm.sourceOverlap) : C.sourceOverlap :=
    ⟨C.symm.transition q.val,(C.symm.transition_maps_and_inverse q.val q.property).1⟩
  have hL : LeftInverse G F :=
    fun p ↦ Subtype.ext (C.transition_maps_and_inverse p.val p.property).2
  have hR : RightInverse G F :=
    fun q ↦ Subtype.ext (C.symm.transition_maps_and_inverse q.val q.property).2
  have hFc : Continuous (fun p : C.sourceOverlap ↦ C.transition p.val) :=
    continuousOn_iff_continuous_domRestrict.1 C.contDiffOn_transition_sourceOverlap.continuousOn
  have hGc : Continuous (fun q : C.symm.sourceOverlap ↦ C.symm.transition q.val) :=
    continuousOn_iff_continuous_domRestrict.1 C.symm.contDiffOn_transition_sourceOverlap.continuousOn
  have hF : Continuous F := hFc.subtype_mk (fun p ↦ (C.transition_maps_and_inverse p.val p.property).1)
  have hG : Continuous G := hGc.subtype_mk (fun q ↦ (C.symm.transition_maps_and_inverse q.val q.property).1)
  exact ⟨⟨F,G,hL,hR⟩,hF,hG⟩

theorem sourceOverlap_approached_by_positive_pairs (p : C.SourceParameter) (hp : p ∈ C.sourceOverlap) :
    ∃ ps : ℕ → C.SourceParameter, ∃ qs : ℕ → C.TargetParameter,
      (∀ k, SewingPositive (ps k) ∧ SewingPositive (qs k) ∧
        C.parentAtTargetArity (ps k) = (C.target.affineNormalizedBodyParent C.target_valid (qs k)).val) ∧
      Tendsto ps atTop (𝓝 p) ∧ Tendsto qs atTop (𝓝 (C.transition p)) := by
  let Pos : Set C.SourceParameter := {p | SewingPositive p}
  have hCl : p ∈ closure (Pos ∩ C.signedOverlap) :=
    C.isOpen_signedOverlap.closure_inter ⟨sewingNonnegative_mem_closure_positive p hp.1,hp.2⟩
  obtain ⟨ps,hps,hlim⟩ := mem_closure_iff_seq_limit.1 hCl
  let qs (k : ℕ) := C.transition (ps k)
  have hc := C.contDiffOn_transition.continuousOn.continuousAt (C.isOpen_regular.mem_nhds hp.2.1)
  refine ⟨ps,qs,fun k ↦ ?_,hlim,hc.tendsto.comp hlim⟩
  obtain ⟨hpos,hEq⟩ := C.transition_positive_parent (ps k) (hps k).1 (hps k).2.1
  exact ⟨(hps k).1,hpos,hEq.symm⟩

/-- The actual mixed-corner overlap for two affine charts, including
the smooth extensions in both signed parameter spaces. -/
theorem cornerOverlap_of_shared_limit
    (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e)
    (ps : ℕ → C.SourceParameter) (qs : ℕ → C.TargetParameter)
    (hps : ∀ k, SewingPositive (ps k)) (hqs : ∀ k, SewingPositive (qs k))
    (hParents : ∀ k, C.parentAtTargetArity (ps k) = (C.target.affineNormalizedBodyParent C.target_valid (qs k)).val)
    (hplim : Tendsto ps atTop (𝓝 p)) (hqlim : Tendsto qs atTop (𝓝 q)) :
    C.transition p = q ∧ C.symm.transition q = p ∧
      p ∈ C.sourceOverlap ∧ q ∈ C.symm.sourceOverlap := by
  have hRev (k : ℕ) : C.symm.parentAtTargetArity (qs k) =
      (C.source.affineNormalizedBodyParent C.source_valid (ps k)).val :=
    C.symm_parentAtTargetArity_eq (ps k) (qs k) (hParents k)
  have hR := C.regular_of_shared_limit p q hp hq ps qs hps hqs hParents hplim hqlim
  have hR' := C.symm.regular_of_shared_limit q p hq hp qs ps hqs hps hRev hqlim hplim
  have hpq := C.transition_eq_of_shared_limit p q hp hq ps qs hps hqs hParents hplim hqlim
  have hqp := C.symm.transition_eq_of_shared_limit q p hq hp qs ps hqs hps hRev hqlim hplim
  refine ⟨hpq,hqp,⟨hp,hR,?_⟩,⟨hq,hR',?_⟩⟩
  · change C.symm.Regular (C.transition p)
    rw [hpq]
    exact hR'
  · change C.Regular (C.symm.transition q)
    rw [hqp]
    exact hR

end JainFirst.NativeInterface.V2.AffineChartPair

