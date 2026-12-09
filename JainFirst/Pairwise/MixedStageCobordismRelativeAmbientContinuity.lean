module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# The true cobordism frame is continuous over the compact strip

Its verified ambient matrix gives a continuous vector in Euclidean space.
A local smooth retraction of the very same embedded target reads back the
actual tangent vector; the derivative of the retraction composed with the
embedding is the identity. No compactified intrinsic frame is postulated.
-/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Square" => ChordInterval × ChordInterval

/-- Continuity uses only the geometric frame and its actual differential
readout; in particular this applies to the zero-H spatial-section centre. -/
theorem continuous_mixedStageCobordismRelativeAmbientFrame
    (inc : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame inc u) :
    Continuous (fun z : Square × E ↦ (⟨u z.1, F.frame z.1 z.2⟩ : TangentBundle I M)) := by
  let g (z : Square × E) : TangentBundle 𝓘(ℝ, W) W := ⟨inc (u z.1), F.matrix z.1 z.2⟩
  have hg : Continuous g := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).symm.continuous.comp
      ((inc.contMDiff.continuous.comp (u.continuous.comp continuous_fst)).prodMk
        ((F.matrix.continuous.comp continuous_fst).clm_apply continuous_snd))
  apply continuous_iff_continuousAt.2
  intro z
  obtain ⟨O,hO,hzO,r,hr,hRI⟩ :=
    (inc.isSmoothEmbedding.isImmersion.isImmersionAt (u z.1)).exists_contMDiffOn_retraction
      inc.isSmoothEmbedding.isEmbedding
  have hrAt {w : W} (hw : w ∈ O) : ContMDiffAt 𝓘(ℝ, W) I ∞ r w :=
    (hr w hw).contMDiffAt (hO.mem_nhds hw)
  have hc : ContinuousAt (fun p ↦ tangentMap 𝓘(ℝ, W) I r (g p)) z :=
    ((hrAt hzO).continuousAt_tangentMap (by simp)).comp hg.continuousAt
  refine hc.congr ?_
  have hNear : ∀ᶠ p in 𝓝 z, inc (u p.1) ∈ O :=
    ((inc.contMDiff.continuous.comp (u.continuous.comp continuous_fst)).continuousAt
      (x := z)).preimage_mem_nhds (hO.mem_nhds hzO)
  filter_upwards [hNear] with p hp
  have hId : r ∘ inc =ᶠ[𝓝 (u p.1)] (id : M → M) := by
    have hh : ∀ᶠ y in 𝓝 (u p.1), inc y ∈ O :=
      (inc.contMDiff.continuous.continuousAt (x := u p.1)).preimage_mem_nhds (hO.mem_nhds hp)
    exact hh.mono fun y hy ↦ hRI y hy
  have hd := hId.mfderiv_eq (I := I) (I' := I)
  rw [mfderiv_comp _ ((hrAt hp).mdifferentiableAt (by simp))
    (inc.contMDiff.mdifferentiableAt (by simp)), mfderiv_id] at hd
  apply TotalSpace.ext (hRI _ hp)
  apply heq_of_eq
  change mfderiv 𝓘(ℝ, W) I r (inc (u p.1)) (F.matrix p.1 p.2) = F.frame p.1 p.2
  rw [F.matrix_eq]
  exact DFunLike.congr_fun hd _

end JainFirst.Pairwise
