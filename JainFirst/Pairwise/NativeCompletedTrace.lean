module

public import JainFirst.Pairwise.IncomingTraceCoordinates
public import JainFirst.Pairwise.NativeCircleCollarFamily

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

/-- The actual nonpolar part of the one-source completed trace. No longitude
cut is imposed here; periodic identification remains a separate construction. -/
def completedCircleTraceDomain {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    Opens completedTraceDomain :=
  ⟨{p | |(completedLocalTrace R ν p).2.im| < 2},
    isOpen_lt ((Complex.continuous_im.comp
      (contMDiff_completedLocalTrace hR ν).continuous.snd).abs) continuous_const⟩

/-- The complete nonpolar trace takes values in the actual complex-height band. -/
def completedCircleTraceGraph {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : completedCircleTraceDomain hR ν) : complexLiftDomain :=
  ⟨completedLocalTrace R ν p.val, p.property⟩

theorem contMDiff_completedCircleTraceGraph {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      (completedCircleTraceGraph hR ν) := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff complexLiftDomain _).mp
  have h := (contMDiff_completedLocalTrace hR ν).comp
    (contMDiff_subtype_val (U := completedCircleTraceDomain hR ν))
  exact h.fst.prodMk_space h.snd

/-- The one-source completed trace with its actual circular fibre in the
native ambient product. Its smoothness does not assert global injectivity
across the periodic longitude seam. -/
def completedCircleTrace {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : completedCircleTraceDomain hR ν × Circle) : ℂ × (UnitSphere × UnitSphere) :=
  complexCircleLift (completedCircleTraceGraph hR ν p.1, p.2)

theorem contMDiff_completedCircleTrace {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    ContMDiff ((𝓘(ℝ).prod (𝓡 1)).prod (𝓡 1))
      (𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))) ∞ (completedCircleTrace hR ν) :=
  contMDiff_complexCircleLift.comp
    (((contMDiff_completedCircleTraceGraph hR ν).comp contMDiff_fst).prodMk contMDiff_snd)

end JainFirst.Pairwise.GraphTrace
