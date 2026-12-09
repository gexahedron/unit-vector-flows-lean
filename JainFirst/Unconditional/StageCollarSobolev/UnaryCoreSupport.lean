module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryData
public import JainFirst.Floer.UnaryStripSides

/-! Compactly supported smooth core representatives transport to the very
same full unary chart. We extend by zero only outside the source where
the native jets are measured; smoothness is within the closed physical
surface including the two boundary edges. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def unaryFieldToPolygon (d : PolygonDomain 1) (ξ : ℝ × ℝ → V) : ℂ → V :=
  d.surface.indicator (ξ ∘ unaryStripCoordinate d)

def unaryFieldToStrip (d : PolygonDomain 1) (ξ : ℂ → V) : ℝ × ℝ → V :=
  closedStrip.indicator (ξ ∘ unaryFullStripChart d)

theorem unaryFieldToPolygon_smooth (d : PolygonDomain 1) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) :
    ContDiffOn ℝ ∞ (unaryFieldToPolygon d ξ) d.surface := by
  refine ContDiffOn.congr (f := ξ ∘ unaryStripCoordinate d) ?_
    (fun z hz ↦ indicator_of_mem hz _)
  exact hξ.comp (fun z hz ↦ (unaryStripCoordinate_contDiffAt d hz).contDiffWithinAt)
    (fun z hz ↦ unaryStripCoordinate_mem d hz)

theorem unaryFieldToStrip_smooth (d : PolygonDomain 1) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) :
    ContDiffOn ℝ ∞ (unaryFieldToStrip d ξ) closedStrip := by
  refine ContDiffOn.congr (f := ξ ∘ unaryFullStripChart d) ?_
    (fun z hz ↦ indicator_of_mem hz _)
  exact hξ.comp (unaryFullStripChart_contDiffOn d) (unaryFullStripChart_bijOn d).mapsTo

omit [NormedSpace ℝ V] in
theorem unaryFieldToPolygon_support (d : PolygonDomain 1) {ξ : ℝ × ℝ → V}
    (hξ : HasCompactSupport ξ) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ d.surface ∧ tsupport (unaryFieldToPolygon d ξ) ⊆ C := by
  have hc : IsClosed (closedStrip : Set (ℝ × ℝ)) := isClosed_Icc.preimage continuous_snd
  let A := tsupport ξ ∩ closedStrip
  let C := unaryFullStripChart d '' A
  have hA : IsCompact A := hξ.inter_right hc
  have hC : IsCompact C :=
    hA.image_of_continuousOn ((unaryFullStripChart_contDiffOn d).continuousOn.mono inter_subset_right)
  refine ⟨C,hC,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (unaryFullStripChart_bijOn d).mapsTo hp.2
  · apply closure_minimal _ hC.isClosed
    intro z hz
    have hs : z ∈ d.surface := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    have hne : ξ (unaryStripCoordinate d z) ≠ 0 := by
      simpa only [unaryFieldToPolygon,indicator_of_mem hs, Function.comp_apply,
        Function.mem_support] using hz
    exact ⟨unaryStripCoordinate d z, ⟨subset_closure hne, unaryStripCoordinate_mem d hs⟩,
      unaryStripChart_coordinate d hs⟩

omit [NormedSpace ℝ V] in
theorem unaryFieldToStrip_support (d : PolygonDomain 1) {ξ : ℂ → V}
    {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ d.surface) (hξ : tsupport ξ ⊆ C) :
    HasCompactSupport (unaryFieldToStrip d ξ) := by
  let A := unaryStripCoordinate d '' C
  have hA : IsCompact A := hC.image_of_continuousOn (fun z hz ↦
    (unaryStripCoordinate_contDiffAt d (hCs hz)).continuousAt.continuousWithinAt)
  apply hA.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hA.isClosed
  intro z hz
  have hs : z ∈ closedStrip := by
    by_contra hn
    exact hz (indicator_of_notMem hn _)
  have hne : ξ (unaryFullStripChart d z) ≠ 0 := by
    simpa only [unaryFieldToStrip,indicator_of_mem hs, Function.comp_apply,
      Function.mem_support] using hz
  exact ⟨unaryFullStripChart d z, hξ (subset_closure hne), unaryStripCoordinate_chart d hs⟩

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryFieldToPolygon_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryFieldToPolygon_support
/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryFieldToStrip_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryFieldToStrip_support
