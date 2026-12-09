module

public import JainFirst.Graph
import Mathlib.Data.Fintype.EquivFin

/-! # Transport of unit flows from finite ordinal labels -/

public section

namespace JainFirst

/-- Relabelling vertices and edges by finite ordinals lifts the small graph result to
arbitrary universes, before choosing any Floer data or coefficients. -/
theorem jainFirst_of_small (h : JainFirstConjecture.{0,0}) : JainFirstConjecture.{u,v} := by
  classical
  intro V E _ _ G hb
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let H : Graph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
    ⟨ev ∘ G.tail ∘ ee.symm, ev ∘ G.head ∘ ee.symm⟩
  have hH : H.Bridgeless := by
    intro cut e he
    obtain ⟨f, hne, hf⟩ := hb (cut ∘ ev) (ee.symm e) he
    exact ⟨ee f, fun heq => hne (ee.eq_symm_apply.mpr heq), by simpa [H] using hf⟩
  obtain ⟨x, hx, hxv⟩ := h H hH
  refine ⟨x ∘ ee, fun e => hx (ee e), fun v => ?_⟩
  have hd := hxv (ev v)
  simp only [Graph.divergence] at hd ⊢
  simpa [H, ← ee.sum_comp] using hd

end JainFirst
