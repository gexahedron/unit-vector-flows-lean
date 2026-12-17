module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! A regular joint zero of index zero is isolated in the original fibre at fixed perturbation. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Unconditional.FixedContinuationFiniteness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X P Y Z M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)

theorem isolated_in_fibre (q : {q : X × (ℝ × P) // q ∈ N ∧ F q = 0})
    (hs : ContDiffAt ℝ ∞ F q.val)
    (h : let D := fderiv ℝ (fun x : X × ℝ ↦ F (x.1,(x.2,q.val.2.2))) (q.val.1,q.val.2.1)
         D.IsFredholm ∧ Surjective D ∧ D.index = 0) :
    ∀ᶠ z in 𝓝 (C.zeroHomeomorph q).val,
      param z = q.val.2.2 → z = (C.zeroHomeomorph q).val := by
  let f (x : X × ℝ) := F (x.1,(x.2,q.val.2.2))
  let j (p : X × ℝ) := (p.1,(p.2,q.val.2.2))
  have hs₀ : ContDiffAt ℝ ∞ F (j (q.val.1,q.val.2.1)) := hs
  have hj : ContDiffAt ℝ ∞ j (q.val.1,q.val.2.1) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  have hs' : ContDiffAt ℝ ∞ f (q.val.1,q.val.2.1) := hs₀.comp _ hj
  obtain ⟨U,hu,hq,hinj⟩ := isolated_regular_zero hs' h.1 h.2.1 h.2.2
  let g (z : C.nativeDomain) :=
    ((C.zeroHomeomorph.symm z).val.1,(C.zeroHomeomorph.symm z).val.2.1)
  have hc : Continuous g := by
    have H := continuous_subtype_val.comp C.zeroHomeomorph.symm.continuous
    exact H.fst.prodMk H.snd.fst
  have ho : IsOpen (Subtype.val '' (g ⁻¹' U)) :=
    C.nativeDomain_open.isOpenMap_subtype_val _ (hu.preimage hc)
  have hm : (C.zeroHomeomorph q).val ∈ Subtype.val '' (g ⁻¹' U) := by
    refine ⟨C.zeroHomeomorph q,?_,rfl⟩
    simpa only [mem_preimage,g,C.zeroHomeomorph.symm_apply_apply] using hq
  filter_upwards [ho.mem_nhds hm] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  intro hp
  let p := C.zeroHomeomorph.symm y
  have he : C.zeroHomeomorph p = y := C.zeroHomeomorph.apply_symm_apply _
  have ha : p.val.2.2 = q.val.2.2 := by rw [← C.parameter_readout p,he,hp]
  have hb : f (p.val.1,p.val.2.1) = f (q.val.1,q.val.2.1) := by
    change F (p.val.1,(p.val.2.1,q.val.2.2)) = F q.val
    rw [← ha]
    exact p.property.2.trans q.property.2.symm
  have heq : (p.val.1,p.val.2.1) = (q.val.1,q.val.2.1) := hinj hy hq hb
  have hval : p = q := Subtype.ext (Prod.ext (congrArg (fun z : X × ℝ ↦ z.1) heq)
    (Prod.ext (congrArg (fun z : X × ℝ ↦ z.2) heq) ha))
  rw [← he,hval]

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
