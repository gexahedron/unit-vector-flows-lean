module

public import JainFirst.Floer.V4.PairExistence.ChordEndCoordinates
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Smooth coordinate coefficients of the actual chord-end equation

The vertical endomorphism in the moving frame remains jointly smooth after
a fixed target chart. Its square identity holds on the full chart target.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Iᵂ" => 𝓘(ℝ, W)
local notation "Iᑫ" => 𝓘(ℝ, ℝ × W)

/-- The moving-frame chart coefficient is jointly smooth in its actual strip
time and ambient coordinate value. -/
theorem contDiffOn_chordEndChartStructure
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) :
    ContDiffOn ℝ ∞ (chordEndChartStructure F ψ) (univ ×ˢ ψ.target) := by
  refine (contDiffOn_clm_apply (f := chordEndChartStructure F ψ)).2 ?_
  intro w
  let U := (univ : Set ℝ) ×ˢ ψ.target
  let x (q : ℝ × W) := ψ.symm q.2
  let B (q : ℝ × W) : TangentSpace I (x q) := mfderiv Iᵂ I ψ.symm q.2 w
  have hsnd : ContMDiff Iᑫ Iᵂ ∞ (Prod.snd : ℝ × W → W) := contDiff_snd.contMDiff
  have hfst : ContMDiff Iᑫ (𝓘(ℝ)) ∞ (Prod.fst : ℝ × W → ℝ) := contDiff_fst.contMDiff
  have hinput : ContMDiff Iᑫ Iᵂ.tangent ∞
      (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W)) := by
    intro q
    refine contMDiffAt_totalSpace_iff.2 ⟨hsnd q, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := w) (x := q) (I := Iᑫ) (I' := Iᵂ) (n := ∞))
  have hψs := ψ.symm.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ψ.open_target.uniqueMDiffOn
  have hB : ContMDiffOn Iᑫ I.tangent ∞
      (fun q ↦ (⟨x q, B q⟩ : TangentBundle I M)) U := by
    have hmap : MapsTo (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W))
        U ((π W (TangentSpace Iᵂ)) ⁻¹' ψ.symm.source) :=
      fun _ hq ↦ hq.2
    apply (hψs.comp hinput.contMDiffOn hmap).congr
    intro q hq
    change (⟨x q, mfderiv Iᵂ I ψ.symm q.2 w⟩ : TangentBundle I M) =
      ⟨x q, mfderivWithin Iᵂ I ψ.symm ψ.target q.2 w⟩
    rw [mfderivWithin_of_mem_nhds (ψ.open_target.mem_nhds hq.2)]
  have hx : ContMDiffOn Iᑫ I ∞ x U :=
    ψ.symm.contMDiffOn.comp hsnd.contMDiffOn (fun _ hq ↦ hq.2)
  let C (q : ℝ × W) : TangentSpace I (x q) := F.tangentEndomorphism (q.1, x q) (B q)
  have hC : ContMDiffOn Iᑫ I.tangent ∞
      (fun q ↦ (⟨x q, C q⟩ : TangentBundle I M)) U :=
    (F.contMDiff_tangentEndomorphism.comp_contMDiffOn
      (hfst.contMDiffOn.prodMk hx)).clm_bundle_apply hB
  have hψ := ψ.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ψ.open_source.uniqueMDiffOn
  have hA : ContMDiffOn Iᑫ Iᵂ.tangent ∞ (fun q : ℝ × W ↦
      (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W)) U := by
    apply (hψ.comp hC (fun _ hq ↦ ψ.map_target hq.2)).congr
    intro q hq
    change (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W) =
      ⟨ψ (x q), mfderivWithin I Iᵂ ψ ψ.source (x q) (C q)⟩
    have hq' : x q ∈ ψ.source := ψ.map_target hq.2
    rw [mfderivWithin_of_mem_nhds (ψ.open_source.mem_nhds hq')]
  exact contMDiffOn_iff_contDiffOn.1
    ((contMDiff_snd_tangentBundle_modelSpace W Iᵂ (n := ∞)).comp_contMDiffOn hA)

omit [FiniteDimensional ℝ W] in
/-- The actual time-dependent coefficient squares to minus the identity in
each point of the chart target. -/
theorem chordEndChartStructure_apply_apply
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (t : ℝ) {y : W} (hy : y ∈ ψ.target)
    (v : W) :
    chordEndChartStructure F ψ (t, y) (chordEndChartStructure F ψ (t, y) v) = -v := by
  let x := ψ.symm y
  let v' : TangentSpace I x := mfderiv Iᵂ I ψ.symm y v
  let A : TangentSpace I x →L[ℝ] W := mfderiv I Iᵂ ψ x
  let J := F.tangentEndomorphism (t, x)
  have hx : x ∈ ψ.source := ψ.map_target hy
  have hAx : A v' = v := ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy v
  have hcomm (w : TangentSpace I x) :
      chordEndChartStructure F ψ (t, y) (A w) = A (J w) := by
    rw [← show ψ x = y from ψ.right_inv hy]
    exact chordEndChartStructure_mfderiv F ψ t hx w
  calc
    _ = chordEndChartStructure F ψ (t, y) (chordEndChartStructure F ψ (t, y) (A v')) :=
      congrArg (chordEndChartStructure F ψ (t, y) ∘ chordEndChartStructure F ψ (t, y)) hAx.symm
    _ = A (J (J v')) := by rw [hcomm, hcomm]
    _ = -v := by
      rw [show J (J v') = -v' from F.tangentEndomorphism_apply_apply (t, x) v', map_neg, hAx]

end JainFirst.Floer.V4
