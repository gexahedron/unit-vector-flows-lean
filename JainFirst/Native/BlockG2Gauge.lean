module

public import JainFirst.Native.BlockG2Translation
import all JainFirst.Native.BlockGPointwise
import all JainFirst.Floer.Strip
import Mathlib.Algebra.Ring.Periodic

/-!
# Uniqueness of native translation gauges

A nonzero longitudinal period is incompatible with the native chord limit of a
nonstationary strip. Consequently the real translation relating two actual
representatives is unique. This is the orbit-separation part of U2; recovery of
a neck coordinate from an arbitrary nearby solution remains separate.
-/

public noncomputable section

open Filter Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false

private theorem periodic_eq_limit {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} {a : ℝ} {l : X} (hper : Periodic f a) (ha : 0 < a)
    (hlim : Tendsto f atTop (𝓝 l)) (s : ℝ) : f s = l := by
  have hseq : Tendsto (fun n : ℕ ↦ s + (n : ℝ) * a) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  have hconst : Tendsto (fun _ : ℕ ↦ f s) atTop (𝓝 l) := by
    exact (hlim.comp hseq).congr (fun n ↦ (hper.nat_mul n) s)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

open Slice.Block

variable {t : ℝ} {input output : Chord t}

/-- The real translation action on every actual nonstationary block strip is free. -/
theorem translation_eq_zero (u : NativeInterface.Strip input output) (hu : u.Nonstationary)
    (a : ℝ) (ha : ∀ s r, u.map (stripParameter (s + a), r) =
      u.map (stripParameter s, r)) : a = 0 := by
  have hper : Periodic u.slice a := fun s ↦ ContinuousMap.ext (ha s)
  have hpos (b : ℝ) (hb : 0 < b) (hpb : Periodic u.slice b) : False := by
    have heq (s : ℝ) : u.slice s = input.val :=
      periodic_eq_limit hpb hb u.tendsto_slice_atInput s
    obtain ⟨s, s', r, hr⟩ := hu
    exact hr (congrArg (fun f : C(ChordInterval, Fin 3 → UnitSphere) ↦ f r)
      ((heq s).trans (heq s').symm))
  rcases lt_trichotomy a 0 with hneg | hzero | hpositive
  · exact False.elim (hpos (-a) (neg_pos.mpr hneg) hper.neg)
  · exact hzero
  · exact False.elim (hpos a hpositive hper)

/-- The translation relating any two native nonstationary representatives is unique. -/
theorem translation_parameter_unique
    (u v : {u : NativeInterface.Strip input output // u.Nonstationary}) (a b : ℝ)
    (ha : ∀ s r, u.val.map (stripParameter s, r) =
      v.val.map (stripParameter (s + a), r))
    (hb : ∀ s r, u.val.map (stripParameter s, r) =
      v.val.map (stripParameter (s + b), r)) : a = b := by
  have hper : ∀ s r, v.val.map (stripParameter (s + (b - a)), r) =
      v.val.map (stripParameter s, r) := by
    intro s r
    have h := (hb (s - a) r).symm.trans (ha (s - a) r)
    have hsa : s - a + a = s := sub_add_cancel s a
    have hsb : s - a + b = s + (b - a) := by ring
    simpa only [hsa, hsb] using h
  have hz := translation_eq_zero v.val v.property (b - a) hper
  exact (sub_eq_zero.mp hz).symm

/-- Equality in the native quotient supplies precisely one real translation witness. -/
theorem exists_unique_translation
    (u v : {u : NativeInterface.Strip input output // u.Nonstationary})
    (h : BlockG.stripModuliPoint u = BlockG.stripModuliPoint v) :
    ∃! a : ℝ, ∀ s r, u.val.map (stripParameter s, r) =
      v.val.map (stripParameter (s + a), r) := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  exact ⟨a, ha, fun b hb ↦ translation_parameter_unique u v b a hb ha⟩

end JainFirst.Native.BlockG2
