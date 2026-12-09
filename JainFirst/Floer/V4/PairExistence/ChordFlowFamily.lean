module

public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smoothness of the pulled complex structure

The moving frame has a jointly smooth native vertical field. Its values on an
initial tangent fibre are exactly the operator coefficients in the chord
spectral realization.
-/

public noncomputable section

open Bundle Function TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsNondegenerate)

include hform

/-- Joint regularity of the actual pulled structure as a tangent-bundle action. -/
theorem contMDiff_chordFlowPulledStructureAction :
    ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M ↦
        (⟨p.2.proj, chordFlowPulledStructure P hform p.2.proj p.1 p.2.2⟩ :
          TangentBundle I M)) := by
  have hfor : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (chordFlow P 0)) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (fun t ↦ chordFlow P t 0)) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  let q (p : ℝ × TangentBundle I M) := chordFlow P 0 p.1 p.2.proj
  let vf (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    chordFlowTangentTransport P hform p.2.proj p.1 p.2.2
  have hq : ContMDiff (𝓘(ℝ).prod I.tangent) I ∞ q :=
    hfor.comp (contMDiff_fst.prodMk
      ((contMDiff_proj (TangentSpace I : M → Type)).comp contMDiff_snd))
  have hvf : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, vf p⟩ : TangentBundle I M)) := by
    refine (hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).congr ?_
    intro p
    change (⟨q p, chordFlowTangentTransport P hform p.2.proj p.1 p.2.2⟩ :
      TangentBundle I M) = ⟨q p, mfderiv I I (chordFlow P 0 p.1) p.2.proj p.2.2⟩
    rw [chordFlowTangentTransport_apply]
  let middle (p : ℝ × TangentBundle I M) : TangentSpace I (q p) :=
    P.complexStructure.tangentEndomorphism (p.1, q p) (vf p)
  have hm : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent ∞
      (fun p ↦ (⟨q p, middle p⟩ : TangentBundle I M)) :=
    (P.complexStructure.contMDiff_tangentEndomorphism.comp (contMDiff_fst.prodMk hq)
      ).clm_bundle_apply hvf
  apply ((hrev.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
    (contMDiff_fst.prodMk hm)).congr
  intro p
  change (⟨p.2.proj, (chordFlowTangentTransport P hform p.2.proj p.1).symm (middle p)⟩ :
    TangentBundle I M) =
    ⟨chordFlow P p.1 0 (q p), mfderiv I I (chordFlow P p.1 0) (q p) (middle p)⟩
  apply congrArg₂ (fun (x : M) (v : E) ↦ (⟨x, v⟩ : TangentBundle I M))
  · exact ((chordFlow_trans P hform 0 p.1 0 p.2.proj).trans
      (chordFlow_self P 0 p.2.proj)).symm
  · exact chordFlowTangentTransport_symm_apply P hform p.2.proj p.1 (middle p)

/-- The smooth target family whose Cauchy–Riemann equation the straightened strip solves. -/
def chordFlowPulledFamily : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤ := by
  let A (q : ℝ × M) : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 :=
    let e := chordFlowTangentTransport P hform q.2 q.1
    e.symm.toContinuousLinearMap.comp ((P.complexStructure.tangentEndomorphism
      (q.1, chordFlow P 0 q.1 q.2)).comp e.toContinuousLinearMap)
  refine ContMDiffAlmostComplexStructureFamily.ofContMDiff A ?_ ?_
  · intro q
    refine (contMDiffAt_hom_bundle_prod_iff A q).2 fun v ↦ ?_
    exact (contMDiff_chordFlowPulledStructureAction P hform (q.1, ⟨q.2, v⟩))
  · intro q v
    change chordFlowPulledStructure P hform q.2 q.1
      (chordFlowPulledStructure P hform q.2 q.1 v) = -v
    exact (chordFlowPulledStructure P hform q.2 q.1).apply_apply v

theorem chordFlowPulledFamily_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    (chordFlowPulledFamily P hform).tangentEndomorphism (t, x) v =
      chordFlowPulledStructure P hform x t v := by
  unfold chordFlowPulledFamily
  rfl

end JainFirst.Floer.V4
