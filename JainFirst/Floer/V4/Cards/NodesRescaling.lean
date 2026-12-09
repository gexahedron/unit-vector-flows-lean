module

public import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-!
# Rescaling at a free boundary node

Smooth domain dependence implies the precise V3 node condition. The Hamiltonian one-form
is multiplied by the derivative of the rescaling, which tends to zero; the complex
structure converges to its value at the attaching point. No solution gluing is asserted.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- The canonical forgotten-node data satisfy node rescaling under smooth domain dependence.
This also covers domains whose initial angle is zero, using squared angle coordinates. -/
theorem boundaryNodeConsistency_of_smoothDomainDependence
    (h : V3.SmoothDomainDependence D) :
    V3.BoundaryNodeConsistency D (boundaryNodeData D) := by
  intro n X d i z ds hds u a hu huz ha x
  let b : ℕ → Fin (n + 2) → ℝ := fun k j ↦ Real.sqrt ((ds k).angle j)
  let b₀ : Fin (n + 2) → ℝ := fun j ↦ Real.sqrt (d.angle j)
  have hb : Tendsto b atTop (𝓝 b₀) :=
    tendsto_pi_nhds.mpr fun j ↦
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hds j)
  have hd := h (n + 2) n X (nodeDomainFamily d) (nodeAngleSet (n + 1))
    (isOpen_nodeAngleSet _) (nodeDomainFamily_smooth d)
  let S : Set ((Fin (n + 2) → ℝ) × ℂ × M) :=
    {p | p.1 ∈ nodeAngleSet (n + 1) ∧ p.2.1 ∈ (nodeDomainFamily d p.1).surface}
  have hp : (b₀, z.val, x) ∈ S := by
    exact ⟨sqrt_angle_mem_nodeAngleSet d, by
      simpa only [b₀, nodeDomainFamily_sqrt] using d.side_subset_surface i z.property⟩
  have hs : Tendsto (fun k ↦ (b k, u k, x)) atTop (𝓝[S] (b₀, z.val, x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hb.prodMk_nhds (huz.prodMk_nhds tendsto_const_nhds), Eventually.of_forall ?_⟩
    intro k
    exact ⟨sqrt_angle_mem_nodeAngleSet (ds k), by
      simpa only [b, nodeDomainFamily_sqrt] using hu k⟩
  have hbr (k) : nodeDomainFamily d (b k) = ds k := nodeDomainFamily_sqrt d (ds k)
  have hbr₀ : nodeDomainFamily d b₀ = d := nodeDomainFamily_sqrt d d
  have ht {Y : Type} [TopologicalSpace Y] (F : PolygonDomain (n + 1) → ℂ → Y)
      (hF : Tendsto (fun k ↦ F (nodeDomainFamily d (b k)) (u k)) atTop
        (𝓝 (F (nodeDomainFamily d b₀) z.val))) :
      Tendsto (fun k ↦ F (ds k) (u k)) atTop (𝓝 (F d z.val)) := by
    have h₀ := congrArg (fun e ↦ F e z.val) hbr₀
    rw [h₀] at hF
    exact Tendsto.congr (fun k ↦ congrArg (fun e ↦ F e (u k)) (hbr k)) hF
  have hr := ht (fun e w ↦ (D.polygonData (n + 1) X e).hamiltonianReal w x)
    ((hd.1.continuousOn _ hp).tendsto.comp hs)
  have hi := ht (fun e w ↦ (D.polygonData (n + 1) X e).hamiltonianImag w x)
    ((hd.2.1.continuousOn _ hp).tendsto.comp hs)
  have hj := ht (fun e w ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
    (((D.polygonData (n + 1) X e).complexStructure w).toEndomorphism x))
    ((hd.2.2.1.continuousOn _ hp).tendsto.comp hs)
  constructor
  · exact (FiberBundle.totalSpaceMk_isInducing (E →L[ℝ] E)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x).tendsto_nhds_iff.mpr hj
  · intro v
    have hav := ha.mul_const v
    have havr := Complex.continuous_re.continuousAt.tendsto.comp hav
    have havi := Complex.continuous_im.continuousAt.tendsto.comp hav
    simpa only [Function.comp_def, zero_mul, Complex.zero_re, Complex.zero_im, zero_add] using
      (havr.mul hr).add (havi.mul hi)

/-- Any node family satisfying the exact forgetful equality has the same rescaling limit. -/
theorem boundaryNodeConsistency_of_forgetful
    (h : V3.SmoothDomainDependence D) (N : V3.BoundaryNodeData D)
    (hN : V3.ForgetfulCompatibleBoundaryNodes D N) :
    V3.BoundaryNodeConsistency D N := by
  intro n X d i z ds hds u a hu huz ha x
  simpa only [(hN n X d i z).2, boundaryNodeData] using
    boundaryNodeConsistency_of_smoothDomainDependence D h n X d i z ds hds u a hu huz ha x

/-- With canonical nodes, only core, smoothness and stable-component consistency remain. -/
theorem perturbationCoherence_of_core_smooth_seidel
    (hcore : V2.PerturbationCore D) (hsmooth : V3.SmoothDomainDependence D)
    (hseidel : SeidelConsistency D) : PerturbationCoherence D :=
  ⟨hcore, hsmooth, boundaryNodeConsistency_of_smoothDomainDependence D hsmooth, hseidel⟩

end JainFirst.Floer.V4
