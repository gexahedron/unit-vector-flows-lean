module

public import JainFirst.Native.StripAnalysis.StripAxisCompactification
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.Floer.Strip

/-! A boundary frame transported back through the asymptotically identity gauge extends to the physical chords. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "End" => (V →L[ℝ] V)
local notation "tail" d => (ite (d = true) (atTop : Filter ℝ) atBot)

/-- A state-independent orientation can be compared along one continuous true frame.
The frame produced here uses the moving planes in the interior and the actual
unmodified constant end frames at the two compactification endpoints. -/
theorem exists_compactified_stripBoundaryFrame_of_gauge
    (P : ℝ → Submodule ℝ V) (Q : Bool → Submodule ℝ V)
    (A : ℝ → End) (hA : ContDiff ℝ ∞ A) (hAi : ∀ s, (A s).IsInvertible)
    (hAt : ∀ d, Tendsto A (tail d) (𝓝 1))
    (B : ℝ → F →L[ℝ] V) (hB : Continuous B) (hBi : ∀ s, Injective (B s))
    (hBar : ∀ s, (B s).range = (P s).map (A s).toLinearMap)
    (E : Bool → F →L[ℝ] V) (hEi : ∀ d, Injective (E d)) (hEr : ∀ d, (E d).range = Q d)
    (hTail : ∀ d, Tendsto B (tail d) (𝓝 (E d))) :
    ∃ C : C(ChordInterval, F →L[ℝ] V),
      (∀ t, Injective (C t)) ∧
      (∀ s, (C (stripParameter s)).range = P s) ∧
      C chordStart = E false ∧ C chordFinish = E true ∧
      (C chordStart).range = Q false ∧ (C chordFinish).range = Q true := by
  let a (s : ℝ) := (A s).inverse
  let b (s : ℝ) := a s ∘L B s
  have haS : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.mpr fun s ↦
    hA.contDiffAt.clm_inverse (hAi s)
  have hb : Continuous b := haS.continuous.clm_comp hB
  have hId : (1 : End).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have hId' : (1 : End).inverse = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
  have ha0 : ContinuousAt (fun K : End ↦ K.inverse) 1 :=
    ((contDiffAt_id : ContDiffAt ℝ 1 id (1 : End)).clm_inverse hId).continuousAt
  have hLim (d : Bool) : Tendsto b (tail d) (𝓝 (E d)) := by
    have h' := ha0.tendsto.comp (hAt d)
    change Tendsto a (tail d) (𝓝 (1 : End).inverse) at h'
    rw [hId'] at h'
    have hc : Continuous (fun p : End × (F →L[ℝ] V) ↦ p.1 ∘L p.2) :=
      continuous_fst.clm_comp continuous_snd
    simpa only [Function.comp_def, ContinuousLinearMap.id_comp] using
      (hc.tendsto (ContinuousLinearMap.id ℝ V, E d)).comp (h'.prodMk_nhds (hTail d))
  have hbr (s : ℝ) : (b s).range = P s := by
    change (a s ∘L B s).toLinearMap.range = P s
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hBar s,
      ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp]
    change (P s).map ((A s).inverse ∘L A s).toLinearMap = P s
    rw [(hAi s).inverse_comp_self]
    exact Submodule.map_id _
  have hbi (s : ℝ) : Injective (b s) := by
    obtain ⟨e, he⟩ := hAi s
    change Injective (fun x ↦ (A s).inverse (B s x))
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm.injective.comp (hBi s)
  obtain ⟨C, hC, hL, hR⟩ := exists_stripAxisCompactification hb (hLim false) (hLim true)
  refine ⟨C, ?_, fun s ↦ (congrArg (fun f : F →L[ℝ] V ↦ f.toLinearMap.range) (hC s)).trans (hbr s), hL, hR, ?_, ?_⟩
  · intro t
    obtain ⟨r, rfl⟩ := stripEndHomeomorph.surjective t
    induction r using EReal.rec with
    | bot =>
      rw [stripEndHomeomorph_bot, hL]
      exact hEi false
    | top =>
      rw [stripEndHomeomorph_top, hR]
      exact hEi true
    | coe s =>
      rw [stripEndHomeomorph_coe, hC]
      exact hbi s
  · rw [hL, hEr false]
  · rw [hR, hEr true]

end JainFirst.Native.StripAnalysis

