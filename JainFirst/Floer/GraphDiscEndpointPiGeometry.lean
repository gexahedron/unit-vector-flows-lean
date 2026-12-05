module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphDiscEndpointTangent
public import JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection

/-!
# Physical endpoint geometry on the actual finite graph product

Every field is assembled on the same completed source and the same
finite product tube as the retained nonlinear section.  The common frame
bound is derived from the finite family of factor bounds.  The state
derivative is the manifold derivative of the actual coordinatewise map.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {ι E H M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "Iπ" => ModelWithCorners.pi fun _ : ι ↦ I

variable {P : ι → ℂ → Submodule ℝ E}
  {A : ι → SmoothAlmostComplexStructure I M}
  {centre : ι → ℂ → M} {support : ι → Set M}

local notation "G" => graphDiscPiDomainEquiv (p := p) P

private theorem graphDiscEndpointPiClauses
    (B : ι → BraneData I M)
    (hB : ∀ i, MDifferentiable (B i).model I (B i).embedding)
    (d : ∀ i, GraphDiscSection (p := p) (P i) (A i) (centre i) (support i))
    (hd : ∀ i, GraphDiscEndpointGeometry (B i) (d i))
    (U core : Set W(graphDiscPiPlanes P))
    (hU : ∀ x ∈ U, ∀ i, G x i ∈ (d i).U)
    (hC : ∀ x ∈ core, ∀ i, G x i ∈ (d i).core)
    (m : W(graphDiscPiPlanes P) → ℂ → ι → M)
    (frame : ∀ x z, TangentSpace Iπ (m x z) ≃L[ℝ] (ι → E))
    (hm : m = graphDiscPiMap (fun i ↦ (d i).map))
    (hf : HEq frame (fun x ↦ graphDiscPiFrame (I := I)
      (graphDiscPiMap (fun i ↦ (d i).map) x) (fun i ↦ (d i).frame (G x i)))) :
    (∀ x ∈ core, ∀ w ∈ discBoundary, ∀ v,
      frame x w v ∈ graphDiscPiPlanes P w ↔
        (graphDiscEndpointPiBrane B).TangentAt (m x w) v) ∧
    (∀ x ∈ core, ∀ (ξ : ℂ → ι → E) (v : W(graphDiscPiPlanes P)),
      ContDiffOn ℝ ∞ ξ closedDisc →
      (v.val : ℂ → (ι → E) × (ι → E) × (ι → E)) =ᵐ[μ] jet ξ →
      ∀ z ∈ closedDisc,
        HasMFDerivAt 𝓘(ℝ) Iπ (fun t : ℝ ↦ m (x + t • v) z) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame x z).symm (ξ z)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ z ∈ closedDisc, ∀ v,
      ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel Iπ (m x z) v‖ ∧
        ‖tangentSpaceCastModel Iπ (m x z) v‖ ≤ C * ‖frame x z v‖) := by
  subst m
  have hframe := eq_of_heq hf
  subst frame
  refine ⟨?_, ?_, ?_⟩
  · intro x hx w hw v
    rw [graphDiscEndpointPiBrane_tangentAt B hB, mem_graphDiscPiPlanes]
    change (∀ i, (d i).frame (G x i) w (v i) ∈ P i w) ↔ _
    exact forall_congr' fun i ↦ (hd i).boundary_tangent (G x i) (hC x hx i) w hw (v i)
  · intro x hx ξ v hξ hraw z hz
    have h (i : ι) := (hd i).state_variation (G x i) (hC x hx i)
      (fun z ↦ ξ z i) (G v i) ((contDiffOn_pi.1 hξ) i)
      (graphDiscPi_represented v hξ hraw i) z hz
    have hpi := TauCeti.hasMFDerivAt_pi h
    have heq : ContinuousLinearMap.pi (fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
          (((d i).frame (G x i) z).symm (ξ z i))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          ((graphDiscPiFrame (I := I) (graphDiscPiMap (fun i ↦ (d i).map) x)
            (fun i ↦ (d i).frame (G x i)) z).symm (ξ z)) := by
      ext t
      rfl
    rw [heq] at hpi
    convert hpi using 1
    funext t i
    simp only [graphDiscPiMap, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  · choose C hCpos hbound using fun i ↦ (hd i).frame_bounds
    have hsum : 0 < ∑ i, C i := Finset.sum_pos (fun i _ ↦ hCpos i) Finset.univ_nonempty
    have hle (i : ι) : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (fun j _ ↦ (hCpos j).le) (Finset.mem_univ i)
    refine ⟨∑ i, C i, hsum, ?_⟩
    intro x hx z hz v
    change (ι → E) at v
    have hi (i : ι) := hbound i (G x i) (hU x hx i) z hz (v i)
    change ‖fun i ↦ (d i).frame (G x i) z (v i)‖ ≤ (∑ i, C i) * ‖v‖ ∧
      ‖v‖ ≤ (∑ i, C i) * ‖fun i ↦ (d i).frame (G x i) z (v i)‖
    constructor
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum.le (norm_nonneg v))).2
      intro i
      exact (hi i).1.trans (mul_le_mul (hle i) (norm_le_pi_norm v i)
        (norm_nonneg _) hsum.le)
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum.le (norm_nonneg _))).2
      intro i
      exact (hi i).2.trans (mul_le_mul (hle i)
        (norm_le_pi_norm (fun j ↦ (d j).frame (G x j) z (v j)) i)
        (norm_nonneg _) hsum.le)

/-- Physical endpoint geometry of any retained literal finite-product
section, on its own neighbourhood and represented core. -/
theorem graphDiscEndpointPiGeometry
    (B : ι → BraneData I M)
    (hB : ∀ i, MDifferentiable (B i).model I (B i).embedding)
    (d : ∀ i, GraphDiscSection (p := p) (P i) (A i) (centre i) (support i))
    (hd : ∀ i, GraphDiscEndpointGeometry (B i) (d i))
    {J : SmoothAlmostComplexStructure Iπ (ι → M)}
    {centre' : ℂ → ι → M} {support' : Set (ι → M)}
    (D : GraphDiscSection (p := p) (graphDiscPiPlanes P) J centre' support')
    (hm : D.map = graphDiscPiMap (fun i ↦ (d i).map))
    (hf : HEq D.frame (fun x ↦ graphDiscPiFrame (I := I)
      (graphDiscPiMap (fun i ↦ (d i).map) x) (fun i ↦ (d i).frame (G x i))))
    (hU : ∀ x ∈ D.U, ∀ i, G x i ∈ (d i).U)
    (hC : ∀ x ∈ D.core, ∀ i, G x i ∈ (d i).core) :
    GraphDiscEndpointGeometry (graphDiscEndpointPiBrane B) D := by
  obtain ⟨ht, hv, hb⟩ := graphDiscEndpointPiClauses B hB d hd
    D.U D.core hU hC D.map D.frame hm hf
  exact ⟨ht, hv, hb⟩

variable [CompleteSpace E]

/-- The actual product constructor retains the required physical factor
regions and frames; hence its same chosen section has all three clauses. -/
theorem graphDiscPiPhysicalSlicedSection_endpointGeometry
    (B : ι → BraneData I M)
    (hB : ∀ i, MDifferentiable (B i).model I (B i).embedding)
    (P : ι → ℂ → Submodule ℝ E) (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure Iπ (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace Iπ y) i, J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (hd : ∀ i, GraphDiscEndpointGeometry (B i) (d i).toGraphDiscSection) :
    GraphDiscEndpointGeometry (graphDiscEndpointPiBrane B)
      (graphDiscPiPhysicalSlicedSection P A J hJ centre support k d a N hactive hconstant).toGraphDiscSection := by
  let hTube := exists_graphDiscPi_tubularRealization (P := P)
    (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
    (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  obtain ⟨_, _, _, _, hUi, hCi, _⟩ := hTube.choose_spec.choose_spec
  apply graphDiscEndpointPiGeometry B hB (fun i ↦ (d i).toGraphDiscSection) hd
    (graphDiscPiPhysicalSlicedSection P A J hJ centre support k d a N hactive hconstant).toGraphDiscSection
    rfl HEq.rfl
  · exact hUi
  · exact hCi

end JainFirst.NativeInterface.V2
