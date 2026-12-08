module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceJointPositiveScaleCoordinate
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCompactifiedCoordinate
public import JainFirst.Floer.StripParameterInverse
import all Mathlib.Basic.Real.Basic

/-!
# Joint continuity on the original compactified strip

The insertion is fixed on a common neighbourhood of both infinite ends.
Consequently its actual compactification is jointly continuous in every
positive scale, including the two original end paths.  The compactification
is identified by its exact finite-strip formula; no new preglue is chosen.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeDiscFacePreglue DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Pos" => Ioi (0 : ℝ)

/-- Joint finite-strip continuity extends to the same compactified maps
when their two tail neighbourhoods agree with fixed continuous maps.
The tail cutoffs are fixed before the varying parameter. -/
theorem continuous_family_of_fixed_compact_tails
    {J M : Type*} [TopologicalSpace J] [TopologicalSpace M]
    (f : J → Point → M) (g : J → C(Square, M))
    (left right : C(Square, M)) (c₁ c₂ : ℝ)
    (hf : ContinuousOn (fun p : J × Point ↦ f p.1 p.2)
      ((univ : Set J) ×ˢ closedStrip))
    (hread : ∀ a s (t : ChordInterval), g a (stripParameter s,t) = f a (s,t))
    (hleft : ∀ a q, q.1 ≤ stripParameter c₁ → g a q = left q)
    (hright : ∀ a q, stripParameter c₂ ≤ q.1 → g a q = right q) :
    Continuous (fun p : J × Square ↦ g p.1 p.2) := by
  have hfst : Continuous (fun p : J × Square ↦ (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hsnd : Continuous (fun p : J × Square ↦ (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  apply continuous_iff_continuousAt.2
  intro p
  by_cases hp : (p.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · let U : Set (J × Square) := {q | (q.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1}
    have hU : IsOpen U := isOpen_Ioo.preimage hfst
    have hi : ContinuousOn
        (fun q : J × Square ↦ (q.1,(finiteStripParameter q.2.1,(q.2.2 : ℝ)))) U :=
      continuous_fst.continuousOn.prodMk
        (((contDiffOn_finiteStripParameter (n := 0)).continuousOn.comp
          hfst.continuousOn (fun _ h ↦ h)).prodMk hsnd.continuousOn)
    have hc := hf.comp hi (fun q _ ↦ ⟨mem_univ _,q.2.2.property⟩)
    have he : (fun q : J × Square ↦ g q.1 q.2) =ᶠ[𝓝 p]
        (fun q : J × Square ↦ f q.1 (finiteStripParameter q.2.1,q.2.2)) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa only [stripParameter_finiteStripParameter q.2.1 hq] using
        hread q.1 (finiteStripParameter q.2.1) q.2.2
    exact (hc.continuousAt (hU.mem_nhds hp)).congr he.symm
  by_cases hp₀ : (p.2.1 : ℝ) ≤ 0
  · have hU : IsOpen {q : J × Square | (q.2.1 : ℝ) < (stripParameter c₁ : ℝ)} :=
      isOpen_lt hfst continuous_const
    have hpU : (p.2.1 : ℝ) < (stripParameter c₁ : ℝ) :=
      hp₀.trans_lt (stripParameter_val_mem_Ioo c₁).1
    have he : (fun q : J × Square ↦ g q.1 q.2) =ᶠ[𝓝 p]
        (fun q : J × Square ↦ left q.2) := by
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact hleft q.1 q.2 (le_of_lt hq)
    exact (left.continuous.comp continuous_snd).continuousAt.congr he.symm
  · have hp₁ : 1 ≤ (p.2.1 : ℝ) := by
      by_contra h
      exact hp ⟨lt_of_not_ge hp₀,lt_of_not_ge h⟩
    have hU : IsOpen {q : J × Square | (stripParameter c₂ : ℝ) < (q.2.1 : ℝ)} :=
      isOpen_lt continuous_const hfst
    have hpU : (stripParameter c₂ : ℝ) < (p.2.1 : ℝ) :=
      (stripParameter_val_mem_Ioo c₂).2.trans_le hp₁
    have he : (fun q : J × Square ↦ g q.1 q.2) =ᶠ[𝓝 p]
        (fun q : J × Square ↦ right q.2) := by
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact hright q.1 q.2 (le_of_lt hq)
    exact (right.continuous.comp continuous_snd).continuousAt.congr he.symm

/-- The unique compactification of the literal cutoff coordinate. -/
def compactDiscCoordinate (side : Bool) (node : ℝ) (ε : Pos) : C(Square, ℂ) :=
  (TrineFace.exists_compactified_actual_discCoordinate side node ε.property).choose

theorem compactDiscCoordinate_mem (side : Bool) (node : ℝ) (ε : Pos) (q : Square) :
    compactDiscCoordinate side node ε q ∈ closedDisc :=
  (TrineFace.exists_compactified_actual_discCoordinate side node ε.property).choose_spec.1 q

theorem compactDiscCoordinate_finite (side : Bool) (node : ℝ) (ε : Pos)
    (s : ℝ) (t : ChordInterval) :
    compactDiscCoordinate side node ε (stripParameter s,t) =
      discCoordinate side node ε.val (s,t) :=
  (TrineFace.exists_compactified_actual_discCoordinate side node ε.property).choose_spec.2.1 s t

theorem compactDiscCoordinate_ends (side : Bool) (node : ℝ) (ε : Pos)
    (t : ChordInterval) :
    compactDiscCoordinate side node ε (chordStart,t) = 1 ∧
      compactDiscCoordinate side node ε (chordFinish,t) = 1 :=
  (TrineFace.exists_compactified_actual_discCoordinate side node ε.property).choose_spec.2.2.1 t

theorem compactDiscCoordinate_tails (side : Bool) (node : ℝ) (ε : Pos)
    (positive : Bool) (q : Square)
    (hq : if positive then stripParameter (node+1/4) ≤ q.1
      else q.1 ≤ stripParameter (node-1/4)) :
    compactDiscCoordinate side node ε q = 1 :=
  (TrineFace.exists_compactified_actual_discCoordinate side node ε.property).choose_spec.2.2.2
    positive q hq

/-- The actual insertion coordinate is continuous jointly on the full
compact square and every positive scale; both original ends are included. -/
theorem continuous_compactDiscCoordinate (side : Bool) (node : ℝ) :
    Continuous (fun p : Pos × Square ↦ compactDiscCoordinate side node p.1 p.2) := by
  apply continuous_family_of_fixed_compact_tails
    (fun ε z ↦ discCoordinate side node ε.val z) (compactDiscCoordinate side node)
    (ContinuousMap.const Square 1) (ContinuousMap.const Square 1) (node-1/4) (node+1/4)
  · have hi : Continuous (fun p : Pos × Point ↦ (p.1.val,p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (contDiffOn_jointPositiveScale_discCoordinate side node).continuousOn.comp
      hi.continuousOn (fun p hp ↦ ⟨p.1.property,hp.2⟩)
  · exact compactDiscCoordinate_finite side node
  · intro ε q hq
    exact compactDiscCoordinate_tails side node ε false q hq
  · intro ε q hq
    exact compactDiscCoordinate_tails side node ε true q hq

end JainFirst.Unconditional.DiscScaleFrames
