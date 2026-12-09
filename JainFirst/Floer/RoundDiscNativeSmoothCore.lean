module

public import JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.NativeInterface.V2.Decorated

/-!
# Smooth actual core of the native compact disc completion

The native completion is the closure of the span of actual smooth
compactly supported boundary-compatible jets. A finite linear combination
of these jets still has an actual smooth representative. Consequently the
represented smooth vectors form a dense core, including after restriction
to a genuine open tube neighbourhood.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Raw" => Lp (E × E × E) p μ
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

private theorem roundDiscClosed_uniqueDiff : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

private theorem ae_roundDiscClosed : ∀ᵐ z ∂μ, z ∈ closedDisc := by
  rw [compactDiscNorm_measure]
  exact (ae_restrict_mem disc.isOpen.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz

/-- Literal smooth jet representatives are closed under finite real-linear
combinations in the native raw three-slot target. -/
private def smoothRoundDiscRawSubmodule : Submodule ℝ Raw where
  carrier := {u | ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
    (u : ℂ → E × E × E) =ᵐ[μ] jet ξ}
  zero_mem' := by
    refine ⟨0, contDiffOn_const, ?_⟩
    filter_upwards [Lp.coeFn_zero (E × E × E) p μ] with z h
    rw [h]
    simp [surfaceJet, compactDiscNorm]
    rfl
  add_mem' := by
    rintro u v ⟨ξ, hξ, hξu⟩ ⟨η, hη, hηv⟩
    refine ⟨ξ + η, hξ.add hη, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hξu, hηv, ae_roundDiscClosed] with z h h₁ h₂ hz
    rw [h, Pi.add_apply, h₁, h₂]
    simp only [surfaceJet, compactDiscNorm, one_smul]
    rw [fderivWithin_add (roundDiscClosed_uniqueDiff z hz)
      ((hξ.differentiableOn (by simp)) z hz) ((hη.differentiableOn (by simp)) z hz)]
    rfl
  smul_mem' := by
    rintro c u ⟨ξ, hξ, hξu⟩
    refine ⟨c • ξ, hξ.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, hξu, ae_roundDiscClosed] with z h h₁ hz
    rw [h, Pi.smul_apply, h₁]
    simp only [surfaceJet, compactDiscNorm, one_smul]
    rw [fderivWithin_const_smul (roundDiscClosed_uniqueDiff z hz)
      ((hξ.differentiableOn (by simp)) z hz) c]
    rfl

/-- The actual smooth fields in a fixed compact-disc completion, with their
original raw jet representatives. -/
def roundDiscNativeSmoothCore (planes : ℂ → Submodule ℝ E) :
    Set (CompactDiscW1p (p := p) planes) :=
  {u | ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
    (u.val : ℂ → E × E × E) =ᵐ[μ] jet ξ}

theorem zero_mem_roundDiscNativeSmoothCore (planes : ℂ → Submodule ℝ E) :
    (0 : CompactDiscW1p (p := p) planes) ∈ roundDiscNativeSmoothCore planes :=
  smoothRoundDiscRawSubmodule.zero_mem

/-- The completion's defining smooth generators still give a dense set of
actual smooth fields after taking their linear span. -/
theorem dense_roundDiscNativeSmoothCore (planes : ℂ → Submodule ℝ E) :
    Dense (roundDiscNativeSmoothCore (p := p) planes) := by
  let G : Set Raw := {u | ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧ HasCompactSupport ξ ∧
    (∀ a : Unit, ∀ w ∈ discBoundary, ξ w ∈ planes w) ∧
    (u : ℂ → E × E × E) =ᵐ[μ] jet ξ}
  let S := Submodule.span ℝ G
  have hS : S ≤ smoothRoundDiscRawSubmodule := Submodule.span_le.2 (by
    rintro _ ⟨ξ, hξ, _, _, h⟩
    exact ⟨ξ, hξ, h⟩)
  intro x
  rw [closure_subtype]
  have hx : x.val ∈ closure (S : Set Raw) := x.property
  apply closure_mono _ hx
  intro u hu
  have hMem : u ∈ CompactDiscW1p (p := p) planes := subset_closure hu
  exact ⟨⟨u, hMem⟩, hS hu, rfl⟩

end JainFirst.NativeInterface.V2
