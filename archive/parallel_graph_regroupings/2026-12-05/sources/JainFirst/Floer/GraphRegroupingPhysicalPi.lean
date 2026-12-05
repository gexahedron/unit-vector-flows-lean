module

public import JainFirst.Floer.GraphRegroupingPhysicalProduct
public import JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.Immersion.Differential

/-! Physical geometry of the EXACT retained finite-Pi section. The
same factor choices supply maps, frames, operators, core and slice. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι E H M : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "Iπ" => ModelWithCorners.pi (fun _ : ι ↦ I)

/-- The actual finite product of the given brane embeddings. -/
def graphRegroupingPiBrane (b : ι → BraneData I M) : BraneData Iπ (ι → M) where
  modelSpace := ∀ i, (b i).modelSpace
  chartSpace := ModelPi fun i ↦ (b i).chartSpace
  model := ModelWithCorners.pi fun i ↦ (b i).model
  carrier := ∀ i, (b i).carrier
  embedding := fun x i ↦ (b i).embedding (x i)

omit [DecidableEq ι] [CompleteSpace E] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
@[simp] theorem graphRegroupingPiBrane_support (b : ι → BraneData I M) :
    (graphRegroupingPiBrane b).support = Set.pi Set.univ (fun i ↦ (b i).support) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩ i _
    exact ⟨y i,rfl⟩
  · intro hx
    choose y hy using fun i ↦ hx i (mem_univ i)
    exact ⟨y,funext hy⟩

omit [DecidableEq ι] [CompleteSpace E] [IsManifold I ∞ M] in
/-- Actual tangent recognition is coordinatewise for the original
finite product embedding, rather than a newly assumed tangent field. -/
theorem graphRegroupingPiBrane_tangentAt (b : ι → BraneData I M)
    (hb : ∀ i, ContMDiff (b i).model I ∞ (b i).embedding)
    (x : ι → M) (v : TangentSpace Iπ x) :
    (graphRegroupingPiBrane b).TangentAt x v ↔ ∀ i, (b i).TangentAt (x i) (v i) := by
  rw [graphRegrouping_tangentAt_iff]
  change (∃ y : (∀ i, (b i).carrier), (fun i ↦ (b i).embedding (y i)) = x ∧
    ∃ w : TangentSpace (ModelWithCorners.pi fun i ↦ (b i).model) y,
      mfderiv (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
        (fun (a : ∀ i, (b i).carrier) i ↦ (b i).embedding (a i)) y w = v) ↔ _
  have hd (y : ∀ i, (b i).carrier)
      (w : TangentSpace (ModelWithCorners.pi fun i ↦ (b i).model) y) :
      mfderiv (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
        (fun a i ↦ (b i).embedding (a i)) y w =
          fun i ↦ mfderiv (b i).model I (b i).embedding (y i) (w i) := by
    have H : HasMFDerivAt (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
        (fun (a : ∀ i, (b i).carrier) i ↦ (b i).embedding (a i)) y
        (ContinuousLinearMap.pi fun i ↦
          (mfderiv (b i).model I (b i).embedding (y i)).comp (ContinuousLinearMap.proj i)) := by
      apply TauCeti.hasMFDerivAt_pi
      intro i
      exact ((hb i).mdifferentiable (by simp) (y i)).hasMFDerivAt.comp y
        (TauCeti.hasMFDerivAt_apply i y)
    rw [H.mfderiv]
    rfl
  constructor
  · rintro ⟨y,hy,w,hw⟩ i
    rw [graphRegrouping_tangentAt_iff]
    change (fun i ↦ (b i).embedding (y i)) = x at hy
    change mfderiv (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
      (fun a i ↦ (b i).embedding (a i)) y w = v at hw
    rw [hd] at hw
    exact ⟨y i,congrFun hy i,w i,congrFun hw i⟩
  · intro hx
    have hi (i : ι) := (graphRegrouping_tangentAt_iff (b i) (x i) (v i)).1 (hx i)
    choose y hy w hw using hi
    refine ⟨y,funext hy,w,?_⟩
    change mfderiv (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
      (fun a i ↦ (b i).embedding (a i)) y w = v
    rw [hd]
    exact funext hw

omit [DecidableEq ι] [CompleteSpace E] in
/-- The genuine finite product embedding is smoothly embedded.  Its
immersion follows from the actual coordinate derivatives, not a tangent
field prescribed on its support. -/
theorem graphRegroupingPiBrane_isSmoothEmbedding [FiniteDimensional ℝ E]
    [I.Boundaryless] (b : ι → BraneData I M)
    [∀ i, IsManifold (b i).model ∞ (b i).carrier]
    [∀ i, (b i).model.Boundaryless]
    (hb : ∀ i, IsSmoothEmbedding (b i).model I ∞ (b i).embedding) :
    IsSmoothEmbedding (graphRegroupingPiBrane b).model Iπ ∞
      (graphRegroupingPiBrane b).embedding := by
  change IsSmoothEmbedding (ModelWithCorners.pi fun i ↦ (b i).model) Iπ ∞
    (fun (x : ∀ i, (b i).carrier) i ↦ (b i).embedding (x i))
  have hs : ContMDiff (ModelWithCorners.pi fun i ↦ (b i).model) Iπ ∞
      (fun (x : ∀ i, (b i).carrier) i ↦ (b i).embedding (x i)) :=
    ContMDiff.piMap fun i ↦ (hb i).contMDiff
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) ?_,
    Topology.IsEmbedding.piMap fun i ↦ (hb i).isEmbedding⟩
  intro y u v huv
  have H : HasMFDerivAt (ModelWithCorners.pi fun i ↦ (b i).model) Iπ
      (fun (a : ∀ i, (b i).carrier) i ↦ (b i).embedding (a i)) y
      (ContinuousLinearMap.pi fun i ↦
        (mfderiv (b i).model I (b i).embedding (y i)).comp (ContinuousLinearMap.proj i)) := by
    apply TauCeti.hasMFDerivAt_pi
    intro i
    exact ((hb i).contMDiff.mdifferentiable (by simp) (y i)).hasMFDerivAt.comp y
      (TauCeti.hasMFDerivAt_apply i y)
  rw [H.mfderiv] at huv
  funext i
  exact (hb i).isImmersion.mfderiv_injective (by simp) (y i) (congrFun huv i)

section Physical

variable [Nonempty ι]

/-- The original chosen whole core projects to the SAME factor cores. -/
theorem graphRegroupingPi_factor_core_mem
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y) (x : W(graphDiscPiPlanes P))
    (hx : x ∈ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).core) (i : ι) : (graphDiscPiDomainEquiv (p := p) P) x i ∈ (d i).core := by
  let ht := exists_graphDiscPi_tubularRealization (P := P)
    (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
    (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose_spec.choose at hx
  exact hCi x hx i

/-- The original chosen whole neighbourhood projects to the SAME factor neighbourhoods. -/
theorem graphRegroupingPi_factor_mem
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y) (x : W(graphDiscPiPlanes P))
    (hx : x ∈ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).U) (i : ι) : (graphDiscPiDomainEquiv (p := p) P) x i ∈ (d i).U := by
  let ht := exists_graphDiscPi_tubularRealization (P := P)
    (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
    (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose at hx
  exact hUi x hx i

/-- Exact factorwise tangent recognition in the original finite Pi frame. -/
theorem graphRegroupingPi_boundary_tangent
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (b : ι → BraneData I M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (hgeom : ∀ i, GraphRegroupingPhysicalClauses (b i) (d i).toGraphDiscSection)
    (x : W(graphDiscPiPlanes P)) (hx : x ∈ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).core)
    (w : ℂ) (hw : w ∈ discBoundary) (v : TangentSpace Iπ ((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map x w)) :
    (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x w v ∈ graphDiscPiPlanes P w ↔
      ∀ i, (b i).TangentAt ((d i).map ((graphDiscPiDomainEquiv (p := p) P) x i) w) (v i) := by
  rw [mem_graphDiscPiPlanes]
  change (∀ i, (d i).frame ((graphDiscPiDomainEquiv (p := p) P) x i) w (v i) ∈ P i w) ↔ _
  apply forall_congr'
  intro i
  exact (hgeom i).boundary_tangent ((graphDiscPiDomainEquiv (p := p) P) x i)
    (graphRegroupingPi_factor_core_mem P A J hJ centre support k d a N hactive hconstant x hx i) w hw (v i)

/-- The represented whole-state variation is the product of the SAME
factor state variations, in the SAME retained physical frame. -/
theorem graphRegroupingPi_state_variation
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (b : ι → BraneData I M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (hgeom : ∀ i, GraphRegroupingPhysicalClauses (b i) (d i).toGraphDiscSection)
    (x : W(graphDiscPiPlanes P)) (hx : x ∈ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).core)
    (ξ : ℂ → ι → E) (v : W(graphDiscPiPlanes P))
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → (ι → E) × (ι → E) × (ι → E)) =ᵐ[μ] jet ξ)
    (z : ℂ) (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) Iπ (fun t : ℝ ↦ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x z).symm (ξ z))) := by
  have hi (i : ι) := (hgeom i).state_variation ((graphDiscPiDomainEquiv (p := p) P) x i)
    (graphRegroupingPi_factor_core_mem P A J hJ centre support k d a N hactive hconstant x hx i)
    (fun w ↦ ξ w i) ((graphDiscPiDomainEquiv (p := p) P) v i) ((contDiffOn_pi.1 hξ) i)
    (graphDiscPi_represented v hξ hraw i) z hz
  have hf : (fun t : ℝ ↦ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map (x + t • v) z) =
      fun t i ↦ (d i).map ((graphDiscPiDomainEquiv (p := p) P) x i + t • (graphDiscPiDomainEquiv (p := p) P) v i) z := by
    funext t i
    change (d i).map ((graphDiscPiDomainEquiv (p := p) P) (x + t • v) i) z = _
    rw [((graphDiscPiDomainEquiv (p := p) P)).map_add,((graphDiscPiDomainEquiv (p := p) P)).map_smul]
    rfl
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x z).symm (ξ z))) =
      ContinuousLinearMap.pi (fun i ↦
        (1 : ℝ →L[ℝ] ℝ).smulRight (((d i).frame ((graphDiscPiDomainEquiv (p := p) P) x i) z).symm (ξ z i))) := by
    rfl
  rw [hf,he]
  exact TauCeti.hasMFDerivAt_pi hi

/-- A finite collection of true frame bounds gives one positive bound
for the literal whole Pi frame and its inverse. -/
theorem graphRegroupingPi_frame_bounds
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (b : ι → BraneData I M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (hgeom : ∀ i, GraphRegroupingPhysicalClauses (b i) (d i).toGraphDiscSection) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).U, ∀ z ∈ closedDisc, ∀ v,
      ‖(graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x z v‖ ≤ C * ‖tangentSpaceCastModel Iπ ((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map x z) v‖ ∧
      ‖tangentSpaceCastModel Iπ ((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map x z) v‖ ≤ C * ‖(graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x z v‖ := by
  choose C hC hbound using fun i ↦ (hgeom i).frame_bounds
  let C₀ := 1 + ∑ i, C i
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith
  have hCi (i : ι) : C i ≤ C₀ := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ (hC j).le) (Finset.mem_univ i)
    dsimp [C₀]
    linarith
  refine ⟨C₀,hC₀,fun x hx z hz v ↦ ?_⟩
  let v₀ : ι → E := v
  let w : ι → E := (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).frame x z v
  have hb (i : ι) : ‖w i‖ ≤ C i * ‖v₀ i‖ ∧ ‖v₀ i‖ ≤ C i * ‖w i‖ := by
    exact hbound i ((graphDiscPiDomainEquiv (p := p) P) x i)
      (graphRegroupingPi_factor_mem P A J hJ centre support k d a N hactive hconstant x hx i) z hz (v₀ i)
  change ‖w‖ ≤ C₀ * ‖v₀‖ ∧ ‖v₀‖ ≤ C₀ * ‖w‖
  constructor
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    exact (hb i).1.trans ((mul_le_mul_of_nonneg_right (hCi i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v₀ i) hC₀.le))
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    exact (hb i).2.trans ((mul_le_mul_of_nonneg_right (hCi i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) hC₀.le))

/-- Every physical clause is constructed for the SAME original Pi
section and the genuine Pi brane embedding. -/
theorem graphRegroupingPi_physicalClauses
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (b : ι → BraneData I M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y)
    (hgeom : ∀ i, GraphRegroupingPhysicalClauses (b i) (d i).toGraphDiscSection)
    (hb : ∀ i, ContMDiff (b i).model I ∞ (b i).embedding) :
    GraphRegroupingPhysicalClauses (graphRegroupingPiBrane b)
      (graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨?_,?_,?_⟩
  · intro x hx w hw v
    exact (graphRegroupingPi_boundary_tangent P A J hJ centre support b k d a N hactive hconstant
      hgeom x hx w hw v).trans
      (graphRegroupingPiBrane_tangentAt b hb ((graphDiscPiPhysicalSlicedSection (p := p) P A J hJ centre support k d a N hactive hconstant).map x w) v).symm
  · exact graphRegroupingPi_state_variation P A J hJ centre support b k d a N hactive hconstant hgeom
  · exact graphRegroupingPi_frame_bounds P A J hJ centre support b k d a N hactive hconstant hgeom

end Physical

end JainFirst.NativeInterface.V2
