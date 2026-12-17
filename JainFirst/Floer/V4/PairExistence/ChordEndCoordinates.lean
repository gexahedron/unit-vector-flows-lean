module

public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
public import JainFirst.StripEndscDarboux
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The time-dependent coefficient in a chord-end Darboux chart

The native vertical family can be read in a smooth chart with its time
parameter unchanged. Compact coefficient bounds use the intrinsic smooth
tangent maps of the chart and inverse chart.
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

/-- The actual vertical endomorphism in a chart at time and coordinate value. -/
@[expose]
def chordEndChartStructure
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (q : ℝ × W) : W →L[ℝ] W :=
  let x := ψ.symm q.2
  let A : TangentSpace I x →L[ℝ] W := mfderiv I Iᵂ ψ x
  let B : W →L[ℝ] TangentSpace I x := mfderiv Iᵂ I ψ.symm q.2
  A.comp ((F.tangentEndomorphism (q.1, x)).comp B)

/-- The chart coefficient is continuous jointly in time and the coordinate value. -/
theorem continuousOn_chordEndChartStructure
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) :
    ContinuousOn (chordEndChartStructure F ψ) (univ ×ˢ ψ.target) := by
  refine (continuousOn_clm_apply (f := chordEndChartStructure F ψ)).2 ?_
  intro w
  let U := (univ : Set ℝ) ×ˢ ψ.target
  let x (q : ℝ × W) := ψ.symm q.2
  let B (q : ℝ × W) : TangentSpace I (x q) := mfderiv Iᵂ I ψ.symm q.2 w
  have hinput : Continuous (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W)) :=
    (tangentBundleModelSpaceHomeomorph Iᵂ).symm.continuous.comp
      (continuous_snd.prodMk continuous_const)
  have hψs := ψ.symm.contMDiffOn.continuousOn_tangentMapWithin (by simp)
    ψ.open_target.uniqueMDiffOn
  have hB : ContinuousOn (fun q ↦ (⟨x q, B q⟩ : TangentBundle I M)) U := by
    have hmap : MapsTo (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W))
        U ((π W (TangentSpace Iᵂ)) ⁻¹' ψ.symm.source) :=
      fun _ hq ↦ hq.2
    apply (hψs.comp hinput.continuousOn hmap).congr
    intro q hq
    change (⟨x q, mfderiv Iᵂ I ψ.symm q.2 w⟩ : TangentBundle I M) =
      ⟨x q, mfderivWithin Iᵂ I ψ.symm ψ.target q.2 w⟩
    rw [mfderivWithin_of_mem_nhds (ψ.open_target.mem_nhds hq.2)]
  have hx : ContinuousOn x U :=
    ψ.symm.contMDiffOn.continuousOn.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  let C (q : ℝ × W) : TangentSpace I (x q) := F.tangentEndomorphism (q.1, x q) (B q)
  have hC : ContinuousOn (fun q ↦ (⟨x q, C q⟩ : TangentBundle I M)) U :=
    (F.contMDiff_tangentEndomorphism.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk hx)).clm_bundle_apply hB
  have hψ := ψ.contMDiffOn.continuousOn_tangentMapWithin (by simp)
    ψ.open_source.uniqueMDiffOn
  have hA : ContinuousOn (fun q : ℝ × W ↦
      (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W)) U := by
    apply (hψ.comp hC (fun _ hq ↦ ψ.map_target hq.2)).congr
    intro q hq
    change (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W) =
      ⟨ψ (x q), mfderivWithin I Iᵂ ψ ψ.source (x q) (C q)⟩
    have hq' : x q ∈ ψ.source := ψ.map_target hq.2
    rw [mfderivWithin_of_mem_nhds (ψ.open_source.mem_nhds hq')]
  exact (contMDiff_snd_tangentBundle_modelSpace W Iᵂ (n := 0)).continuous.comp_continuousOn hA

variable {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ W] in
/-- In a Darboux chart, tameness of the native family is tameness for the
constant coordinate form. -/
theorem chordEndChartStructure_tame
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (σ : SymplecticForm W)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I Iᵂ ψ y v) (mfderiv I Iᵂ ψ y w))
    (hF : ∀ t x (v : TangentSpace I x), v ≠ 0 → 0 < form.eval₂ x v (F.tangentEndomorphism (t, x) v))
    (t : ℝ) {y : W} (hy : y ∈ ψ.target) (v : W) (hv : v ≠ 0) :
    0 < σ v (chordEndChartStructure F ψ (t, y) v) := by
  let x := ψ.symm y
  let v' : TangentSpace I x := mfderiv Iᵂ I ψ.symm y v
  have hxs : x ∈ ψ.source := ψ.map_target hy
  have he : (mfderiv I Iᵂ ψ x v' : W) = v :=
    ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy v
  have hv' : v' ≠ 0 := by
    intro h
    have h' := congrArg (fun w : TangentSpace I x ↦ (mfderiv I Iᵂ ψ x w : W)) h
    exact hv (he.symm.trans (h'.trans (map_zero (mfderiv I Iᵂ ψ x))))
  have hd := hform x hxs v' (F.tangentEndomorphism (t, x) v')
  rw [he] at hd
  exact hd ▸ hF t x v' hv'

omit [FiniteDimensional ℝ W] in
/-- The coordinate coefficient intertwines the actual tangent endomorphism with
the forward chart differential, at every point of its source. -/
theorem chordEndChartStructure_mfderiv
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (t : ℝ) {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    chordEndChartStructure F ψ (t, ψ x) (mfderiv I Iᵂ ψ x v) =
      mfderiv I Iᵂ ψ x (F.tangentEndomorphism (t, x) v) := by
  have he : (mfderiv Iᵂ I ψ.symm (ψ x) (mfderiv I Iᵂ ψ x v) : E) = v :=
    ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx v
  have hx' := ψ.left_inv hx
  change mfderiv I Iᵂ ψ (ψ.symm (ψ x)) (F.tangentEndomorphism (t, ψ.symm (ψ x))
    (mfderiv Iᵂ I ψ.symm (ψ x) (mfderiv I Iᵂ ψ x v))) = _
  exact (congrArg (fun w : E ↦ (mfderiv I Iᵂ ψ (ψ.symm (ψ x))
    (F.tangentEndomorphism (t, ψ.symm (ψ x)) w) : W)) he).trans
    (congrArg (fun z : M ↦ (mfderiv I Iᵂ ψ z (F.tangentEndomorphism (t, z) v) : W)) hx')

end JainFirst.Floer.V4
