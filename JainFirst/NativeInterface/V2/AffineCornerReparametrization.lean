module

public import JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import all JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
import all JainFirst.NativeInterface.V2.AffineCornerTransitionLimits
import all JainFirst.NativeInterface.V2.AffineCornerReadback
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Sequences

/-!
Transport the same affine mixed-corner transitions through smooth signed
coordinate changes onto open images. The conjugation carries both the
actual positive parents and the nonnegative relative-open neighborhoods.
-/

open Filter Function Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- A smooth signed sewing reparametrization defined on the full source.
The positive and closed sewing cones have the same meaning in both
parameterizations. -/
structure SignedSewingReparametrization (n b : ℕ) where
  chart : OpenPartialHomeomorph (SewingParameters n b) (SewingParameters n b)
  source_univ : chart.source = Set.univ
  forward_smooth : ContDiff ℝ ∞ chart
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  positive_iff (p : SewingParameters n b) : SewingPositive (chart p) ↔ SewingPositive p
  nonnegative_iff (p : SewingParameters n b) : (∀ e, 0 ≤ (chart p).1 e) ↔ ∀ e, 0 ≤ p.1 e

namespace SignedSewingReparametrization

variable {n b : ℕ} (F : SignedSewingReparametrization n b)

theorem mem_source (p : SewingParameters n b) : p ∈ F.chart.source := by
  rw [F.source_univ]
  trivial

theorem apply_mem_target (p : SewingParameters n b) : F.chart p ∈ F.chart.target :=
  F.chart.map_source (F.mem_source p)

theorem left_inv (p : SewingParameters n b) : F.chart.symm (F.chart p) = p :=
  F.chart.left_inv (F.mem_source p)

end SignedSewingReparametrization

namespace AffineChartPair

variable {O : Type} (C : AffineChartPair O)
  (F : SignedSewingReparametrization C.source.edges C.source.bodyCount)
  (G : SignedSewingReparametrization C.target.edges C.target.bodyCount)

/-- The raw signed transition expressed in the supplied sewing coordinates. -/
def reparamTransition (p : C.SourceParameter) : C.TargetParameter :=
  G.chart.symm (C.transition (F.chart p))

/-- Restrict the raw overlap to the images of the two signed charts. -/
def reparamOverlap : Set C.SourceParameter :=
  {p | F.chart p ∈ C.sourceOverlap ∧ C.transition (F.chart p) ∈ G.chart.target}

private def reparamSignedOverlap : Set C.SourceParameter :=
  F.chart ⁻¹' (C.signedOverlap ∩ C.transition ⁻¹' G.chart.target)

private theorem isOpen_reparamSignedOverlap : IsOpen (C.reparamSignedOverlap F G) := by
  have hCont : ContinuousOn C.transition C.signedOverlap :=
    C.contDiffOn_transition.continuousOn.mono (fun _ hp ↦ hp.1)
  have hO := hCont.isOpen_inter_preimage C.isOpen_signedOverlap G.chart.open_target
  exact F.forward_smooth.continuous.isOpen_preimage _ hO

theorem reparamOverlap_nonnegative : C.reparamOverlap F G ⊆ {p | ∀ e, 0 ≤ p.1 e} :=
  fun p hp ↦ (F.nonnegative_iff p).1 (C.sourceOverlap_nonnegative hp.1)

theorem reparamOverlap_relOpen :
    IsOpen {p : {p : C.SourceParameter // ∀ e, 0 ≤ p.1 e} | p.val ∈ C.reparamOverlap F G} := by
  have hEq : {p : {p : C.SourceParameter // ∀ e, 0 ≤ p.1 e} | p.val ∈ C.reparamOverlap F G} =
      Subtype.val ⁻¹' C.reparamSignedOverlap F G := by
    ext p
    exact ⟨fun hp ↦ ⟨hp.1.2,hp.2⟩,
      fun hp ↦ ⟨⟨(F.nonnegative_iff p.val).2 p.property,hp.1⟩,hp.2⟩⟩
  rw [hEq]
  exact continuous_subtype_val.isOpen_preimage _ (C.isOpen_reparamSignedOverlap F G)

theorem contDiffOn_reparamTransition : ContDiffOn ℝ ∞ (C.reparamTransition F G) (C.reparamOverlap F G) := by
  have h : ContDiffOn ℝ ∞ (C.transition ∘ F.chart) (C.reparamOverlap F G) :=
    C.contDiffOn_transition.comp F.forward_smooth.contDiffOn (fun _ hp ↦ hp.1.2.1)
  exact G.inverse_smooth.comp h (fun _ hp ↦ hp.2)

private theorem reparamTransition_maps_and_inverse (p : C.SourceParameter) (hp : p ∈ C.reparamOverlap F G) :
    C.reparamTransition F G p ∈ C.symm.reparamOverlap G F ∧
      C.symm.reparamTransition G F (C.reparamTransition F G p) = p := by
  let x := F.chart p
  let y := C.transition x
  let q := C.reparamTransition F G p
  have hG : G.chart q = y := G.chart.right_inv hp.2
  obtain ⟨hY,hI⟩ := C.transition_maps_and_inverse x hp.1
  constructor
  · change G.chart q ∈ C.symm.sourceOverlap ∧ C.symm.transition (G.chart q) ∈ F.chart.target
    rw [hG,hI]
    exact ⟨hY,F.apply_mem_target p⟩
  · change F.chart.symm (C.symm.transition (G.chart q)) = p
    rw [hG,hI]
    exact F.left_inv p

/-- The raw overlap homeomorphism transported to the new sewing cones. -/
def reparamOverlapHomeomorph : C.reparamOverlap F G ≃ₜ C.symm.reparamOverlap G F := by
  let f (p : C.reparamOverlap F G) : C.symm.reparamOverlap G F :=
    ⟨C.reparamTransition F G p.val,(C.reparamTransition_maps_and_inverse F G p.val p.property).1⟩
  let g (q : C.symm.reparamOverlap G F) : C.reparamOverlap F G :=
    ⟨C.symm.reparamTransition G F q.val,(C.symm.reparamTransition_maps_and_inverse G F q.val q.property).1⟩
  have hL : LeftInverse g f :=
    fun p ↦ Subtype.ext (C.reparamTransition_maps_and_inverse F G p.val p.property).2
  have hR : RightInverse g f :=
    fun q ↦ Subtype.ext (C.symm.reparamTransition_maps_and_inverse G F q.val q.property).2
  have hf : Continuous (fun p : C.reparamOverlap F G ↦ C.reparamTransition F G p.val) :=
    continuousOn_iff_continuous_domRestrict.1 (C.contDiffOn_reparamTransition F G).continuousOn
  have hg : Continuous (fun q : C.symm.reparamOverlap G F ↦ C.symm.reparamTransition G F q.val) :=
    continuousOn_iff_continuous_domRestrict.1 (C.symm.contDiffOn_reparamTransition G F).continuousOn
  have hF : Continuous f := hf.subtype_mk (fun p ↦
    (C.reparamTransition_maps_and_inverse F G p.val p.property).1)
  have hG : Continuous g := hg.subtype_mk (fun q ↦
    (C.symm.reparamTransition_maps_and_inverse G F q.val q.property).1)
  exact ⟨⟨f,g,hL,hR⟩,hF,hG⟩

/-- At positive points the conjugation uses exactly the same normalized
parents as the raw transition in physical parameters. -/
theorem reparamTransition_positive_parent (p : C.SourceParameter) (hp : SewingPositive p)
    (h : p ∈ C.reparamOverlap F G) :
    SewingPositive (C.reparamTransition F G p) ∧
      (C.target.affineNormalizedBodyParent C.target_valid (G.chart (C.reparamTransition F G p))).val =
        C.parentAtTargetArity (F.chart p) := by
  have H := C.transition_positive_parent (F.chart p) ((F.positive_iff p).2 hp) h.1.2.1
  have hg : G.chart (C.reparamTransition F G p) = C.transition (F.chart p) := G.chart.right_inv h.2
  refine ⟨(G.positive_iff (C.reparamTransition F G p)).1 ?_,?_⟩
  · rw [hg]
    exact H.1
  · rw [hg]
    exact H.2

theorem reparamTransition_eq_of_parent_eq (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : SewingPositive p) (hq : SewingPositive q)
    (he : C.parentAtTargetArity (F.chart p) = (C.target.affineNormalizedBodyParent C.target_valid (G.chart q)).val) :
    C.reparamTransition F G p = q := by
  unfold reparamTransition
  rw [C.transition_eq_of_parent_eq (F.chart p) (G.chart q) ((F.positive_iff p).2 hp) ((G.positive_iff q).2 hq) he]
  exact G.left_inv q

/-- Shared limits in the new coordinates are the same shared limits in
the physical charts. The signed conjugation recovers both exact values. -/
theorem reparamCornerOverlap_of_shared_limit
    (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e)
    (ps : ℕ → C.SourceParameter) (qs : ℕ → C.TargetParameter)
    (hps : ∀ k, SewingPositive (ps k)) (hqs : ∀ k, SewingPositive (qs k))
    (hParents : ∀ k, C.parentAtTargetArity (F.chart (ps k)) =
      (C.target.affineNormalizedBodyParent C.target_valid (G.chart (qs k))).val)
    (hplim : Tendsto ps atTop (𝓝 p)) (hqlim : Tendsto qs atTop (𝓝 q)) :
    C.reparamTransition F G p = q ∧ C.symm.reparamTransition G F q = p ∧
      p ∈ C.reparamOverlap F G ∧ q ∈ C.symm.reparamOverlap G F := by
  obtain ⟨hP,hQ,hU,hV⟩ := C.cornerOverlap_of_shared_limit (F.chart p) (G.chart q)
    ((F.nonnegative_iff p).2 hp) ((G.nonnegative_iff q).2 hq)
    (fun k ↦ F.chart (ps k)) (fun k ↦ G.chart (qs k))
    (fun k ↦ (F.positive_iff (ps k)).2 (hps k)) (fun k ↦ (G.positive_iff (qs k)).2 (hqs k))
    hParents (F.forward_smooth.continuous.continuousAt.tendsto.comp hplim)
    (G.forward_smooth.continuous.continuousAt.tendsto.comp hqlim)
  refine ⟨?_,?_,⟨hU,?_⟩,⟨hV,?_⟩⟩
  · unfold reparamTransition
    rw [hP]
    exact G.left_inv q
  · unfold reparamTransition
    rw [hQ]
    exact F.left_inv p
  · rw [hP]
    exact G.apply_mem_target q
  · rw [hQ]
    exact F.apply_mem_target p

/-- Every point in the transported overlap is approached by exact
positive matching parent pairs in the new coordinates. -/
theorem reparamOverlap_approached_by_positive_pairs (p : C.SourceParameter) (hp : p ∈ C.reparamOverlap F G) :
    ∃ ps : ℕ → C.SourceParameter, ∃ qs : ℕ → C.TargetParameter,
      (∀ k, SewingPositive (ps k) ∧ SewingPositive (qs k) ∧
        C.parentAtTargetArity (F.chart (ps k)) =
          (C.target.affineNormalizedBodyParent C.target_valid (G.chart (qs k))).val) ∧
      Tendsto ps atTop (𝓝 p) ∧ Tendsto qs atTop (𝓝 (C.reparamTransition F G p)) := by
  let Pos : Set C.SourceParameter := {p | SewingPositive p}
  have hNear : p ∈ C.reparamSignedOverlap F G := ⟨hp.1.2,hp.2⟩
  have hCl : p ∈ closure (Pos ∩ C.reparamSignedOverlap F G) :=
    (C.isOpen_reparamSignedOverlap F G).closure_inter
      ⟨sewingNonnegative_mem_closure_positive p (C.reparamOverlap_nonnegative F G hp),hNear⟩
  obtain ⟨ps,hps,hlim⟩ := mem_closure_iff_seq_limit.1 hCl
  let qs (k : ℕ) := C.reparamTransition F G (ps k)
  have hCo : ContinuousAt C.transition (F.chart p) :=
    C.contDiffOn_transition.continuousOn.continuousAt (C.isOpen_regular.mem_nhds hp.1.2.1)
  have hG : ContinuousAt G.chart.symm (C.transition (F.chart p)) :=
    G.inverse_smooth.continuousOn.continuousAt (G.chart.open_target.mem_nhds hp.2)
  have hI : ContinuousAt (C.transition ∘ F.chart) p :=
    hCo.comp F.forward_smooth.continuous.continuousAt
  have hc : ContinuousAt (C.reparamTransition F G) p := by
    exact ContinuousAt.comp (f := C.transition ∘ F.chart) (x := p)
      (g := G.chart.symm) hG hI
  refine ⟨ps,qs,fun k ↦ ?_,hlim,hc.tendsto.comp hlim⟩
  have hPosF := (F.positive_iff (ps k)).2 (hps k).1
  have hS : ps k ∈ C.reparamOverlap F G :=
    ⟨⟨fun e ↦ (hPosF e).le,(hps k).2.1⟩,(hps k).2.2⟩
  obtain ⟨hPos,hParent⟩ := C.reparamTransition_positive_parent F G (ps k) (hps k).1 hS
  exact ⟨(hps k).1,hPos,hParent.symm⟩

end AffineChartPair

end JainFirst.NativeInterface.V2

