module

public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.NativeInterface.V2.Strips
import JainFirst.GluingSpliceSpectral
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual differential of the chord flow straightens the end structure

The conjugated complex structures are continuous on the fixed tangent fibre.
This is proved with the smooth tangent maps of the forward and reverse time
maps, so no continuity of coordinate-dependent chart derivatives is needed.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsNondegenerate)

include hform

/-- Actual tangent transport from time zero at the specified point. -/
def chordFlowTangentTransport (x : M) (t : ℝ) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (chordFlow P 0 t x) :=
  timeDependentFlowMFDerivEquiv (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 0 t x

theorem chordFlowTangentTransport_apply (x : M) (t : ℝ) (v : TangentSpace I x) :
    chordFlowTangentTransport P hform x t v = mfderiv I I (chordFlow P 0 t) x v := by
  exact timeDependentFlowMFDerivEquiv_apply (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 0 t x v

theorem chordFlowTangentTransport_symm_apply (x : M) (t : ℝ)
    (v : TangentSpace I (chordFlow P 0 t x)) :
    (chordFlowTangentTransport P hform x t).symm v =
      mfderiv I I (chordFlow P t 0) (chordFlow P 0 t x) v := by
  exact timeDependentFlowMFDerivEquiv_symm_apply (chordVectorField_complete P hform) (by simp)
    (chordVectorField_smooth P hform) 0 t x v

/-- The end structure in the frame pulled back by the actual Hamiltonian flow. -/
def chordFlowPulledStructure (x : M) (t : ℝ) : AlmostComplexStructure E where
  toLinearMap := (chordFlowTangentTransport P hform x t).symm.toLinearMap.comp
    ((P.complexStructure.tangentEndomorphism (t, chordFlow P 0 t x)).toLinearMap.comp
      (chordFlowTangentTransport P hform x t).toLinearMap)
  square_neg := by
    ext v
    let e := chordFlowTangentTransport P hform x t
    let J := P.complexStructure.tangentEndomorphism (t, chordFlow P 0 t x)
    change e.symm (J (e (e.symm (J (e v))))) = -v
    rw [e.apply_symm_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
      map_neg, e.symm_apply_apply]

/-- The conjugation is continuous in the fixed initial tangent fibre. -/
theorem continuous_chordFlowPulledStructure (x : M) :
    Continuous (chordFlowPulledStructure P hform x) := by
  apply AlmostComplexStructure.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro u
  have hfor : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (chordFlow P 0)) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hrev : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry (fun t ↦ chordFlow P t 0)) :=
    (chordFlow_contMDiff P hform).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hc : ContMDiff 𝓘(ℝ) I ∞ (fun t ↦ chordFlow P 0 t x) :=
    hfor.comp (contMDiff_id.prodMk contMDiff_const)
  have ht : ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t ↦ (⟨chordFlow P 0 t x, chordFlowTangentTransport P hform x t u⟩ :
        TangentBundle I M)) := by
    refine ((hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (⟨x, u⟩ : TangentBundle I M))))).congr ?_
    intro t
    change (⟨chordFlow P 0 t x, chordFlowTangentTransport P hform x t u⟩ :
      TangentBundle I M) = ⟨chordFlow P 0 t x, mfderiv I I (chordFlow P 0 t) x u⟩
    rw [chordFlowTangentTransport_apply]
  let q (t : ℝ) := chordFlow P 0 t x
  let middle (t : ℝ) : TangentSpace I (q t) :=
    P.complexStructure.tangentEndomorphism (t, q t) (chordFlowTangentTransport P hform x t u)
  have hm : ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t ↦ (⟨q t, middle t⟩ : TangentBundle I M)) :=
    (P.complexStructure.contMDiff_tangentEndomorphism.comp (contMDiff_id.prodMk hc)
      ).clm_bundle_apply ht
  have hb := (hrev.contMDiff_tangentMap_family (n := ∞) (by simp)).comp
    (contMDiff_id.prodMk hm)
  apply (FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace I : M → Type) x
    ).isInducing.continuous_iff.mpr
  apply hb.continuous.congr
  intro t
  change (⟨chordFlow P t 0 (q t), mfderiv I I (chordFlow P t 0) (q t) (middle t)⟩ :
    TangentBundle I M) = ⟨x, (chordFlowTangentTransport P hform x t).symm (middle t)⟩
  apply congrArg₂ (fun (y : M) (v : E) ↦ (⟨y, v⟩ : TangentBundle I M))
  · exact (chordFlow_trans P hform 0 t 0 x).trans (chordFlow_self P 0 x)
  · exact (chordFlowTangentTransport_symm_apply P hform x t (middle t)).symm

end JainFirst.Floer.V4
