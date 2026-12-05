module

public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Immersion
import all JainFirst.NativeInterface.V2.Data

/-! Tangent recognition depends on the actual embedded support.  The
transition between two smooth embeddings is constructed with their true
inverse on that support; it is not supplied as a tangent-identification
premise. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

private theorem actualTangent_iff (b : BraneData I M) (x : M)
    (v : TangentSpace I x) :
    b.TangentAt x v ↔ ∃ y : b.carrier, b.embedding y = x ∧
      ∃ w : TangentSpace b.model y, mfderiv b.model I b.embedding y w = v := by
  constructor
  · rintro ⟨y,hy,hv⟩
    rcases hv with ⟨w,⟨a,ha⟩,hw⟩
    refine ⟨y,hy,a,?_⟩
    change mfderiv b.model I b.embedding y a = w at ha
    change w = v at hw
    exact ha.trans hw
  · rintro ⟨y,hy,w,hw⟩
    exact ⟨y,hy,⟨mfderiv b.model I b.embedding y w,⟨w,rfl⟩,hw⟩⟩

private theorem actualTangent_mono (b c : BraneData I M)
    (hb : IsSmoothEmbedding b.model I ∞ b.embedding)
    (hc : ContMDiff c.model I ∞ c.embedding)
    (h : c.support ⊆ b.support) (x : M) (v : TangentSpace I x) :
    c.TangentAt x v → b.TangentAt x v := by
  rw [actualTangent_iff,actualTangent_iff]
  rintro ⟨y,hy,w,hw⟩
  let : Nonempty b.carrier := by
    obtain ⟨z,_⟩ := h ⟨y,rfl⟩
    exact ⟨z⟩
  let f : c.carrier → b.carrier := invFun b.embedding ∘ c.embedding
  have hfval : b.embedding ∘ f = c.embedding := by
    funext z
    exact invFun_eq (h ⟨z,rfl⟩)
  have hfcomp : ContMDiff c.model I ∞ (b.embedding ∘ f) := hfval ▸ hc
  have hfc : Continuous f :=
    hb.isEmbedding.isInducing.continuous_iff.2 hfcomp.continuous
  have hfs : ContMDiffAt c.model b.model ∞ f y :=
    (ContMDiffAt.iff_comp_isImmersionAt (hb.isImmersion.isImmersionAt (f y))).2
      ⟨hfc.continuousAt,hfcomp.contMDiffAt⟩
  have hd := mfderiv_comp y (hb.contMDiff.mdifferentiable (by simp) (f y))
    (hfs.mdifferentiableAt (by simp))
  refine ⟨f y,(congrFun hfval y).trans hy,
    mfderiv c.model b.model f y w,?_⟩
  have hv := DFunLike.congr_fun hd w
  rw [hfval] at hv
  exact hv.symm.trans hw

/-- Two genuine smooth embeddings with the same actual support have
the same tangent images, even when their source models differ. -/
theorem graphRegrouping_tangentAt_of_support_eq (b c : BraneData I M)
    (hb : IsSmoothEmbedding b.model I ∞ b.embedding)
    (hc : IsSmoothEmbedding c.model I ∞ c.embedding)
    (h : b.support = c.support) (x : M) (v : TangentSpace I x) :
    b.TangentAt x v ↔ c.TangentAt x v := by
  exact ⟨actualTangent_mono c b hc hb.contMDiff (by rw [h]) x v,
    actualTangent_mono b c hb hc.contMDiff (by rw [h]) x v⟩

/-- Only the tangent predicate is transported.  The original section,
represented-state derivatives and the same two-sided bounds are retained. -/
theorem GraphRegroupingPhysicalClauses.of_support_eq
    [IsManifold I ∞ M]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {centre : ℂ → M} {support : Set M}
    {d : GraphDiscSection (p := p) P J centre support}
    (b c : BraneData I M)
    (hb : IsSmoothEmbedding b.model I ∞ b.embedding)
    (hc : IsSmoothEmbedding c.model I ∞ c.embedding)
    (h : b.support = c.support) (hd : GraphRegroupingPhysicalClauses b d) :
    GraphRegroupingPhysicalClauses c d := by
  refine ⟨?_,hd.state_variation,hd.frame_bounds⟩
  intro x hx w hw v
  exact (hd.boundary_tangent x hx w hw v).trans
    (graphRegrouping_tangentAt_of_support_eq b c hb hc h _ v)

end JainFirst.NativeInterface.V2
