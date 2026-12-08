module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualCompact
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingOpenGraph
import all JainFirst.StripCompactnessRescaling

/-! Exact closed-half-plane smooth lift and area readback to a locally tame graph. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationCentralEquationPassage ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_open_boundary_graph_window_lift
    (U : Opens M) (base : U) {u : ℂ → M} {O : Set ℂ} (hO : IsOpen O)
    (hO1 : O ⊆ {z | z.im < 1}) (hu : ContMDiffOn IC I ∞ u (HP ∩ O))
    (huU : MapsTo u (HP ∩ O) U)
    (hEq : ∀ z ∈ O, 0 < z.im → mfderiv IC I u z Complex.I =
      J (u z) (mfderiv IC I u z (1 : ℂ))) :
    let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
    let JU := restrictGraphStructure J U
    ∃ w : ℂ → U, ContMDiffOn IC I ∞ w (HP ∩ O) ∧
      EqOn (Subtype.val ∘ w) u (HP ∩ O) ∧
      (∀ z ∈ HP ∩ O, mfderivWithin IC I w HP z Complex.I =
        JU (w z) (mfderivWithin IC I w HP z (1 : ℂ))) ∧
      (∀ z ∈ O, 0 < z.im → boundaryAreaDensity ΩU w HP z = boundaryAreaDensity form u HP z) := by
  classical
  let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
  let JU := restrictGraphStructure J U
  let w (z : ℂ) : U := if h : u z ∈ U then ⟨u z,h⟩ else base
  have hRead (z : ℂ) (hz : z ∈ HP ∩ O) : (w z : M) = u z := by
    change ↑(if h : u z ∈ U then (⟨u z,h⟩ : U) else base) = u z
    have hmem : u z ∈ U := huU hz
    rw [dite_eq_left hmem]
  have hW : ContMDiffOn IC I ∞ w (HP ∩ O) :=
    (ContMDiffOn.subtypeVal_comp_iff U _ _).mp (hu.congr hRead)
  refine ⟨w,hW,hRead,?_,?_⟩
  · have hCRint (z : ℂ) (hz : z ∈ O) (him : 0 < z.im) :
      mfderiv IC I (w) z Complex.I = JU (w z) (mfderiv IC I (w) z (1 : ℂ)) := by
      have hN := (hO.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hz,him⟩
      have heq : (Subtype.val : U → M) ∘ w =ᶠ[𝓝 z] u :=
        Filter.mem_of_superset hN (fun t (ht : t ∈ O ∩ {q : ℂ | 0 < q.im}) ↦
          hRead t ⟨(show 0 < t.im from ht.2).le,ht.1⟩)
      let L := Manifold.tangentSpaceOpenEquiv (I := I) (w z)
      have hD (a : ℂ) : L (mfderiv IC I (w) z a) = mfderiv IC I (u) z a := by
        have hh := DFunLike.congr_fun (heq.mfderiv_eq (I := IC) (I' := I)) a
        erw [Manifold.mfderiv_subtype_val_comp_apply] at hh
        erw [Manifold.tangentSpaceOpenEquiv_apply]
        exact hh
      have hJ :
          JU (w z) (mfderiv IC I (w) z (1 : ℂ)) =
            L.symm (J (w z : M) (L (mfderiv IC I (w) z (1 : ℂ)))) := by
        rw [show JU = restrictGraphStructure J U from rfl,restrictGraphStructure,
          ContMDiffAlmostComplexStructure.toSmooth_apply,
          ContMDiffAlmostComplexStructure.restrictOpen_apply,
          SmoothAlmostComplexStructure.toContMDiff_apply]
      have hbase := hRead z ⟨him.le,hz⟩
      apply L.injective
      erw [hJ,ContinuousLinearEquiv.apply_symm_apply,hD,hD,hbase]
      exact hEq z hz him
    have hS : HP ∩ O = complexStrip ∩ O := by
      ext z
      change (0 ≤ z.im ∧ z ∈ O) ↔ (z.im ∈ Icc (0 : ℝ) 1 ∧ z ∈ O)
      exact ⟨fun h ↦ ⟨⟨h.1,(show z.im < 1 from hO1 h.2).le⟩,h.2⟩,
        fun h ↦ ⟨h.1.1,h.2⟩⟩
    intro z hz
    have hh := closed_graph_equation_of_interior (J := JU) hO (hS ▸ hW)
      (fun z hz ↦ hCRint z hz.2 hz.1.1) z (hS ▸ hz)
    rw [← hS,mfderivWithin_inter (hO.mem_nhds hz.2)] at hh
    exact hh
  · intro z hzO hiPos
    have hNh : HP ∈ 𝓝 z := mem_of_superset
      ((isOpen_lt continuous_const continuous_im).mem_nhds hiPos) (fun t hh ↦ (show 0 < t.im from hh).le)
    have hN := (hO.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hzO,hiPos⟩
    have heq : (Subtype.val : U → M) ∘ w =ᶠ[𝓝 z] u :=
      Filter.mem_of_superset hN (fun t (ht : t ∈ O ∩ {q : ℂ | 0 < q.im}) ↦
        hRead t ⟨(show 0 < t.im from ht.2).le,ht.1⟩)
    have hD (a : ℂ) : (mfderiv IC I (w) z a : E) = mfderiv IC I (u) z a := by
      have hh := DFunLike.congr_fun (heq.mfderiv_eq (I := IC) (I' := I)) a
      erw [Manifold.mfderiv_subtype_val_comp_apply] at hh
      exact hh
    have hbase := hRead z ⟨hiPos.le,hzO⟩
    simp only [boundaryAreaDensity,mfderivWithin_of_mem_nhds hNh]
    change (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form
      : SmoothTwoForm I U).eval₂ _ _ _ = _
    rw [SmoothForm.eval₂_mpullback,Manifold.mfderiv_subtype_val]
    erw [Manifold.tangentSpaceOpenEquiv_apply,Manifold.tangentSpaceOpenEquiv_apply,hD,hD,hbase]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_open_boundary_graph_window_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_open_boundary_graph_window_lift
