module

public import JainFirst.Unconditional.ContinuationLevelClass.SignedStripMiddleCut
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuationPhysicalTimeRectangleRead
public import JainFirst.Floer.StripParameterTopology
import Mathlib.Tactic.Ring
import all JainFirst.Floer.SignedSquareHomotopy

/-!
# The middle piece has the original positive physical rectangular clock

Finite physical bounds are read through the same literal compactified
strip parameter. This turns the compact labelled class difference
into the native finite rectangle needed by the sphere excision,
without replacing any actual strip ends or boundary labels.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

variable {M O : Type} [TopologicalSpace M]

/-- The actual square read on physical R² with the repository's literal
longitudinal compactification and transverse clamp. -/
def signedStripPhysicalMap (f : C(Sq,M)) : C(ℝ × ℝ,M) :=
  ⟨stripMap f,f.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))⟩

/-- The genuine finite middle clock on the same original strip. -/
def signedStripMiddlePhysicalClock (a b : ℝ) :
    Path (stripParameter a) (stripParameter b) :=
  ⟨⟨fun t ↦ stripParameter (a+(b-a)*(t:ℝ)),continuous_stripParameter.comp (by fun_prop)⟩,
    by simp,
    by
      change stripParameter (a+(b-a)*(1:ℝ)) = stripParameter b
      exact congrArg stripParameter (by ring)⟩

theorem stripPhysicalMap_label0 (L : O → Set M) (lo : O)
    (f : C(Sq,M)) (hf : ∀ t, f (t,0) ∈ L lo) (s : ℝ) :
    signedStripPhysicalMap f (s,0) ∈ L lo := by
  change f (stripParameter s,chordParameter 0) ∈ L lo
  rw [show chordParameter (0:ℝ) = (0:CI) by exact projIcc_of_mem zero_le_one (by simp)]
  exact hf _

theorem stripPhysicalMap_label1 (L : O → Set M) (hi : O)
    (f : C(Sq,M)) (hf : ∀ t, f (t,1) ∈ L hi) (s : ℝ) :
    signedStripPhysicalMap f (s,1) ∈ L hi := by
  change f (stripParameter s,chordParameter 1) ∈ L hi
  rw [show chordParameter (1:ℝ) = (1:CI) by exact projIcc_of_mem zero_le_one (by simp)]
  exact hf _

private theorem stripPhysicalMap_affine_middle (f : C(Sq,M)) (a b : ℝ) :
    physicalTimeRectangleRead (signedStripPhysicalMap f) a b =
      f.comp (squareLengthReparam (signedStripMiddlePhysicalClock a b).toContinuousMap) := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change f (stripParameter (a+(b-a)*(s:ℝ)),chordParameter (t:ℝ)) =
    f (stripParameter (a+(b-a)*(s:ℝ)),t)
  rw [show chordParameter (t:ℝ) = t from projIcc_of_mem zero_le_one t.property]

private theorem middlePhysicalClass (L : O → Set M) (lo hi : O)
    (f : C(Sq,M)) (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    (a b : ℝ) :
    patchRectangleClass L lo hi (signedStripPhysicalMap f) a b 0 1
        (stripPhysicalMap_label0 L lo f hf₀) (stripPhysicalMap_label1 L hi f hf₁) =
      signedSquareClass L lo hi
        (f.comp (squareLengthReparam (signedStripMiddlePhysicalClock a b).toContinuousMap))
        (fun t ↦ hf₀ (signedStripMiddlePhysicalClock a b t))
        (fun t ↦ hf₁ (signedStripMiddlePhysicalClock a b t)) := by
  let F := physicalTimeRectangleRead (signedStripPhysicalMap f) a b
  let G := f.comp (squareLengthReparam (signedStripMiddlePhysicalClock a b).toContinuousMap)
  have hFG : F = G := stripPhysicalMap_affine_middle f a b
  have hG₀ (t : CI) : G (t,0) ∈ L lo := hf₀ (signedStripMiddlePhysicalClock a b t)
  have hG₁ (t : CI) : G (t,1) ∈ L hi := hf₁ (signedStripMiddlePhysicalClock a b t)
  have hF₀ (t : CI) : F (t,0) ∈ L lo := hFG.symm ▸ hG₀ t
  have hF₁ (t : CI) : F (t,1) ∈ L hi := hFG.symm ▸ hG₁ t
  refine (patchRectangleClass_eq_physicalTimeRectangleRead L lo hi (signedStripPhysicalMap f) a b
    (stripPhysicalMap_label0 L lo f hf₀) (stripPhysicalMap_label1 L hi f hf₁) hF₀ hF₁).trans ?_
  exact signedSquareClass_congr L lo hi hFG hF₀ hF₁ hG₀ hG₁

/-- The original whole compactified class difference equals the single
finite native rectangle difference, whenever the two *whole* unchanged
exterior pieces match. -/
theorem signedSquareClass_diff_eq_actual_physical_middle_rectangle
    (L : O → Set M) (lo hi : O) (f g : C(Sq,M))
    (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    (hg₀ : ∀ t, g (t,0) ∈ L lo) (hg₁ : ∀ t, g (t,1) ∈ L hi)
    (a b : ℝ) (hAgree : ∀ s t : CI,
      s ≤ stripParameter a ∨ stripParameter b ≤ s → f (s,t) = g (s,t)) :
    signedSquareClass L lo hi f hf₀ hf₁ - signedSquareClass L lo hi g hg₀ hg₁ =
      patchRectangleClass L lo hi (signedStripPhysicalMap f) a b 0 1
        (stripPhysicalMap_label0 L lo f hf₀) (stripPhysicalMap_label1 L hi f hf₁) -
      patchRectangleClass L lo hi (signedStripPhysicalMap g) a b 0 1
        (stripPhysicalMap_label0 L lo g hg₀) (stripPhysicalMap_label1 L hi g hg₁) := by
  rw [middlePhysicalClass L lo hi f hf₀ hf₁ a b,middlePhysicalClass L lo hi g hg₀ hg₁ a b]
  exact signedSquareClass_diff_eq_middle_coordinate_piece L lo hi f g hf₀ hf₁ hg₀ hg₁
    (signedStripMiddlePhysicalClock a b) hAgree

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_diff_eq_actual_physical_middle_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_diff_eq_actual_physical_middle_rectangle
