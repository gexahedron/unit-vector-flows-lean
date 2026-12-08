module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionNormalization
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsPhysicalBound
import all JainFirst.StripCompactnessRescaling

/-! The horizontal shift of the exact selected window translates both
the original physical base and the literal graph; it changes neither
the within-closed-strip derivative nor the Hofer norm. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "L" => Complex.equivRealProdCLM

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Exact closed-domain derivative equality, including at either
physical boundary. The translated original complex point is not
replaced by the local shifted coordinate. -/
theorem compact_selected_originalEmbeddedGraph_fderivWithin_shift
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ complexStrip) :
    fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
        complexStrip z =
      fderivWithin ℝ (originalEmbeddedBubbleGraph ι (u (σ n))) complexStrip (z + (a n : ℂ)) := by
  let f := originalEmbeddedBubbleGraph ι (u (σ n))
  let t (z : ℂ) := z + (a n : ℂ)
  have hTS : MapsTo t complexStrip complexStrip := by
    intro x hx
    simpa only [t,StripCompactness.complexStrip,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero]
      using hx
  have hId : Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n =
      fun x ↦ f (t x) - ((a n,0),0) := by
    funext x
    apply Prod.ext
    · change L x = L (x + (a n : ℂ)) - (a n,0)
      rw [map_add,show L (a n : ℂ) = (a n,0) from rfl,add_sub_cancel_right]
    · change ι (selectedBubbleWindowMap u σ a n (L x)) =
        ι (stripMap (u (σ n)).map (L (x + (a n : ℂ)))) - 0
      rw [sub_zero,map_add,show L (a n : ℂ) = (a n,0) from rfl,selectedBubbleWindowMap_eq]
  have hd := (originalEmbeddedBubbleGraph_smooth (sphereProductInclusion_contMDiff (Dart E))
    (u (σ n))).differentiableOn (by simp) (t z) (hTS hz)
  have ht : HasFDerivAt t (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const (a n : ℂ)
  have hcomp := (hd.hasFDerivWithinAt.comp z ht.hasFDerivWithinAt hTS)
  rw [ContinuousLinearMap.comp_id] at hcomp
  rw [hId]
  exact (hcomp.sub_const _).fderivWithin (Extraction.uniqueDiffOn_complexStrip z hz)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_originalEmbeddedGraph_fderivWithin_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_originalEmbeddedGraph_fderivWithin_shift
