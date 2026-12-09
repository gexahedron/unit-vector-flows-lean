module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedJets

/-! Marked-tail trace only. At the actual compact disc core one keeps
its original moving boundary plane; the fixed reference plane here is
used only on the given local marked-chart images. -/

@[expose] public noncomputable section

open Complex Function Set

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {V : Type*} {E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the actual edge images in the local marked charts are used to
check the matched tail. In particular no globally flat Maslov boundary
or fixed reference frame near the physical `-1` core is required. -/
theorem markedPuncture_matchedLocalFramedTail_mem_attachingTrace
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (planes : Bool → ℝ → Submodule ℝ E) (Λ : Submodule ℝ V)
    (fS fD : ℂ → V) (hMatch : fS 0 = fD 1)
    (S D : Set ℂ) (hS0 : 0 ∈ S) (hD1 : 1 ∈ D)
    (hfS : ∀ z ∈ S, z.im = 0 → fS z ∈ Λ)
    (hfD : ∀ z ∈ D, ‖z‖ = 1 → fD z ∈ Λ)
    (AStrip ADisc : Point → V →L[ℝ] E) (UStrip UDisc : Set Point)
    (hImageStrip : ∀ s : ℝ, (s,sideTime upper) ∈ UStrip →
      sideCoordinate upper node (s,sideTime upper) ∈ S)
    (hImageDisc : ∀ s : ℝ, (s,sideTime upper) ∈ UDisc →
      discCoordinate upper node ε (s,sideTime upper) ∈ D)
    (hAStrip : ∀ s : ℝ, (s,sideTime upper) ∈ UStrip →
      MapsTo (AStrip (s,sideTime upper)) (Λ : Set V) (planes upper s : Set E))
    (hADisc : ∀ s : ℝ, (s,sideTime upper) ∈ UDisc →
      MapsTo (ADisc (s,sideTime upper)) (Λ : Set V) (planes upper s : Set E)) :
    (∀ s : ℝ, (s,sideTime upper) ∈ UStrip →
      markedPunctureFramedTail AStrip fS (sideCoordinate upper node) (fD 1) (s,sideTime upper)
        ∈ planes upper s) ∧
    (∀ s : ℝ, (s,sideTime upper) ∈ UDisc →
      markedPunctureFramedTail ADisc fD (discCoordinate upper node ε) (fD 1) (s,sideTime upper)
        ∈ planes upper s) := by
  have hNS : fD 1 ∈ Λ := hMatch ▸ hfS 0 hS0 (by simp)
  have hND : fD 1 ∈ Λ := hfD 1 hD1 (by simp)
  constructor
  · intro s hs
    exact hAStrip s hs (Λ.sub_mem (hfS _ (hImageStrip s hs)
      (by simpa only [sideTime] using sideCoordinate_attach_im upper node s)) hNS)
  · intro s hs
    exact hADisc s hs (Λ.sub_mem (hfD _ (hImageDisc s hs)
      (by simpa only [sideTime] using discCoordinate_attach_norm upper node s hε)) hND)

/-- Subtract an explicitly supplied actual nodal lift only where the
chosen scalar cutoff is supported. Away from that support the original
section, including its moving trace at the disc core, is unchanged. -/
def markedPunctureCutNodalSub (κ : Point → ℝ) (u : Point → E)
    (A : Point → V →L[ℝ] E) (n : V) (p : Point) : E :=
  u p - κ p • A p n

/-- Membership in both original native trace planes after subtracting the
given cutoff-supported lift. Only on the actual nonzero support at the
attaching side is membership of the lift itself needed. -/
theorem markedPuncture_cutNodalSub_mem_nativeTraces
    (upper : Bool) (planes : Bool → ℝ → Submodule ℝ E)
    (κ : Point → ℝ) (u : Point → E) (A : Point → V →L[ℝ] E) (n : V)
    (U : Set Point) (hSupp : Function.support κ ⊆ U)
    (hOpp : ∀ s : ℝ, (s,sideTime (!upper)) ∉ U)
    (hu : ∀ (side : Bool) (s : ℝ), u (s,sideTime side) ∈ planes side s)
    (hLift : ∀ s : ℝ, (s,sideTime upper) ∈ U →
      A (s,sideTime upper) n ∈ planes upper s) :
    ∀ (side : Bool) (s : ℝ),
      markedPunctureCutNodalSub κ u A n (s,sideTime side) ∈ planes side s := by
  intro side s
  by_cases hκ : κ (s,sideTime side) = 0
  · simpa only [markedPunctureCutNodalSub,hκ,zero_smul,sub_zero] using hu side s
  · have hp : (s,sideTime side) ∈ U := hSupp hκ
    have he : side = upper := by
      by_contra hn
      have hf : side = !upper := by cases side <;> cases upper <;> simp_all
      exact hOpp s (by simpa only [hf] using hp)
    subst side
    exact (planes upper s).sub_mem (hu upper s)
      ((planes upper s).smul_mem (κ (s,sideTime upper)) (hLift s hp))

/-- The cutoff-supported subtraction is the original section on the
entire complement of the declared support set, including any separate
core region chosen disjoint from that support. -/
theorem markedPuncture_cutNodalSub_eqOn_off_support
    (κ : Point → ℝ) (u : Point → E) (A : Point → V →L[ℝ] E) (n : V)
    (U : Set Point) (hSupp : Function.support κ ⊆ U) :
    EqOn (markedPunctureCutNodalSub κ u A n) u Uᶜ := by
  intro p hp
  have hκ : κ p = 0 := by
    by_contra hn
    exact hp (hSupp hn)
  simp only [markedPunctureCutNodalSub,hκ,zero_smul,sub_zero]

/-- If the cutoff stays off the physical disc centre, the original core
readback is retained exactly, even though the common vector subtracted
on the supported marked tail is `fD 1`. The actual signed core coordinate
is `-1`, and its own given frame need not equal the tail-range comparison. -/
theorem markedPuncture_cutNodalSub_keeps_marked_disc_core
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (κ : Point → ℝ) (u : Point → E) (A : Point → V →L[ℝ] E)
    (C : V →L[ℝ] E) (fD : ℂ → V)
    (U : Set Point) (hSupp : Function.support κ ⊆ U)
    (hCore : (node,sideTime upper) ∉ U)
    (hRead : u (node,sideTime upper) =
      C (fD (discCoordinate upper node ε (node,sideTime upper)))) :
    markedPunctureCutNodalSub κ u A (fD 1) (node,sideTime upper) = C (fD (-1)) := by
  have hCenter : discCoordinate upper node ε (node,sideTime upper) - 1 = (-1 : ℂ) - 1 := by
    simpa only [markedPunctureFramedTail,id_eq,ContinuousLinearMap.id_apply] using
      markedPuncture_framedDiscTail_at_coreCenter upper node hε
        (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) id
  have hDisc : discCoordinate upper node ε (node,sideTime upper) = -1 := sub_left_inj.mp hCenter
  calc
    _ = u (node,sideTime upper) :=
      markedPuncture_cutNodalSub_eqOn_off_support κ u A (fD 1) U hSupp hCore
    _ = _ := by rw [hRead,hDisc]

/-- Where the actual physical section has the given literal arm readback
and the cutoff is one, the supported subtraction is exactly the previously
computed framed tail. This is a pointwise formula, not a completed
equivalence or the construction of the readback. -/
theorem markedPuncture_cutNodalSub_eq_framedTail_at
    (κ : Point → ℝ) (u : Point → E) (A : Point → V →L[ℝ] E) (n : V)
    (f : ℂ → V) (ψ : Point → ℂ) {p : Point}
    (hκ : κ p = 1) (hu : u p = A p (f (ψ p))) :
    markedPunctureCutNodalSub κ u A n p = markedPunctureFramedTail A f ψ n p := by
  rw [markedPunctureCutNodalSub,hu,hκ,one_smul,markedPunctureFramedTail,map_sub]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_matchedLocalFramedTail_mem_attachingTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_matchedLocalFramedTail_mem_attachingTrace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_mem_nativeTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_mem_nativeTraces

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eq_framedTail_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eq_framedTail_at

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eqOn_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eqOn_off_support

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_keeps_marked_disc_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_keeps_marked_disc_core
