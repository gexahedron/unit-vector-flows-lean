module

public import JainFirst.Unconditional.DiscRightInverse.Abstract
public import JainFirst.Floer.RoundDiscEndpointChart
public import JainFirst.Floer.DiscPotential
import all JainFirst.Floer.RoundDiscEndpointChart

/-!
# One choice of the witnesses of a published disc endpoint chart (lane `disc_right_inverse`, D5)

The published endpoint contract of a disc representative is the `Prop`
`DiscEndpointChart brane J u p exponent` (`JainFirst/Floer/RoundDiscEndpointChart.lean`), an
existential over the completed source, the nonlinear section, its slice, the base point and the
intrinsic evaluation. `EndpointChartData brane J u p exponent` keeps ONE choice of ALL its witnesses
with ALL its clauses as fields (`discEndpointChart_iff`: the `Prop` holds iff such a datum exists, so
nothing is lost or added).

From the fields: the disc operator `operator` (the full derivative of the section restricted to the
marked slice) is Fredholm of index `dim L` and onto; the disc evaluation `discEvaluation` (the
derivative of the intrinsic evaluation) is onto on the kernel of `operator`
(`discEvaluation_kernel_onto`); and it READS the physical tangent vector of a smooth variation at the
mark `1` through the tangent map of the brane embedding at the base point
(`EndpointChartData.discEvaluation_reading`, the analogue of `DiscFaceChart.discEvaluation_reading`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512


variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ", " q ")" => SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
  (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ P) q

/-- ONE choice of all witnesses of `DiscEndpointChart brane J u p exponent`, with all its clauses. -/
structure EndpointChartData (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
    {L : Set M} {B : DiscClass L} (u : MarkedDisc J 1 B) (p : L) (exponent : ℝ≥0∞)
    [Fact (1 ≤ exponent)] where
  planes : ℂ → Submodule ℝ E
  U : Set W(planes, exponent)
  core : Set W(planes, exponent)
  map : W(planes, exponent) → ℂ → M
  frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E
  residual : W(planes, exponent) → Lp E exponent μD
  slice : W(planes, exponent) →L[ℝ] ℝ × ℝ
  orbit₀ : W(planes, exponent)
  orbit₁ : W(planes, exponent)
  open_U : IsOpen U
  zero_core : 0 ∈ core
  core_subset : core ⊆ U
  core_dense : U ⊆ closure core
  map_zero : map 0 = u.map.val.toFun
  residual_smooth : ContDiffOn ℝ ∞ residual U
  residual_zero : residual 0 = 0
  tube : TubularChartRealization (I := I) Floer.closedDisc μD exponent jet
    (ContinuousLinearMap.id ℝ _) (W(planes, exponent)).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ))
    U core map
  physical : ∀ q ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map q) Floer.closedDisc ∧
    (residual q : ℂ → E) =ᵐ[μD]
      (fun w ↦ frame q w (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm Complex.I) -
        J (map q w) (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm 1))))
  boundary_tangent : ∀ q ∈ core, ∀ w ∈ Floer.discBoundary, ∀ z,
    frame q w z ∈ planes w ↔ brane.TangentAt (map q w) z
  state_variation : ∀ q ∈ core, ∀ (ξ : ℂ → E) (x : W(planes, exponent)),
    ContDiffOn ℝ ∞ ξ Floer.closedDisc →
    (x.val : ℂ → E × E × E) =ᵐ[μD] jet ξ →
    ∀ w ∈ Floer.closedDisc, HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ map (q + t • x) w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame q w).symm (ξ w)))
  frame_bounds : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ U, ∀ w ∈ Floer.closedDisc, ∀ z,
    ‖frame q w z‖ ≤ C * ‖tangentSpaceCastModel I (map q w) z‖ ∧
      ‖tangentSpaceCastModel I (map q w) z‖ ≤ C * ‖frame q w z‖
  orbit₀_physical : (orbit₀.val : ℂ → E × E × E) =ᵐ[μD]
    jet (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (1 - w ^ 2))))
  orbit₁_physical : (orbit₁.val : ℂ → E × E × E) =ᵐ[μD]
    jet (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (Complex.I * (1 - w) ^ 2))))
  slice₀ : slice orbit₀ = (1, 0)
  slice₁ : slice orbit₁ = (0, 1)
  quotientChart : ∃ e : OpenPartialHomeomorph {q : slice.ker // residual q.val = 0}
      (DiscModuli J 1 B),
    e.source = {q | q.val.val ∈ U} ∧ (Quotient.mk _ u) ∈ e.target ∧
    ∀ q : slice.ker, q.val ∈ U → ∀ hf : residual q.val = 0,
      ∃ w : MarkedDisc J 1 B,
        w.mark 0 = ⟨1, by simp [Floer.discBoundary]⟩ ∧
        EqOn w.map.val.toFun (map q.val) Floer.closedDisc ∧
        e ⟨q, hf⟩ = Quotient.mk _ w
  /-- The base point of the brane chart. -/
  centre : brane.carrier
  /-- The intrinsic evaluation at the mark `1`. -/
  evaluation : slice.ker → brane.modelSpace
  centre_embedding : brane.embedding centre = p.val
  lift : ∀ q : slice.ker, q.val ∈ U → ∃ z : brane.carrier,
    brane.embedding z = map q.val 1 ∧ z ∈ (extChartAt brane.model centre).source ∧
    evaluation q = extChartAt brane.model centre z - extChartAt brane.model centre centre
  hasFDerivAt_residual : HasFDerivAt residual (fderiv ℝ residual 0) 0
  hasFDerivAt_evaluation : HasFDerivAt evaluation (fderiv ℝ evaluation 0) 0
  fixed_orbit₀ : fderiv ℝ residual 0 orbit₀ = 0
  fixed_orbit₁ : fderiv ℝ residual 0 orbit₁ = 0
  fixed_fredholm : (fderiv ℝ residual 0).IsFredholm
  fixed_index : (fderiv ℝ residual 0).index = Module.finrank ℝ brane.modelSpace + 2
  sliced_fredholm : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := slice.ker)
    (F := Lp E exponent μD) ((fderiv ℝ residual 0).comp slice.ker.subtypeL)
  sliced_index : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker)
    (F := Lp E exponent μD) ((fderiv ℝ residual 0).comp slice.ker.subtypeL) =
      Module.finrank ℝ brane.modelSpace
  sliced_surjective : Surjective ((fderiv ℝ residual 0).comp slice.ker.subtypeL)
  kernel_onto : ∀ z, ∃ x, (fderiv ℝ residual 0).comp slice.ker.subtypeL x = 0 ∧
    fderiv ℝ evaluation 0 x = z

variable {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {B : DiscClass L} {u : MarkedDisc J 1 B} {p : L} {exponent : ℝ≥0∞}
  [Fact (1 ≤ exponent)]

/-- **The published `Prop` is exactly the existence of one such datum.** -/
theorem discEndpointChart_iff :
    DiscEndpointChart brane J u p exponent ↔ Nonempty (EndpointChartData brane J u p exponent) := by
  constructor
  · rintro ⟨planes, U, core, map, frame, f, slice, o₀, o₁, hU, h0, hcs, hcd, hm0, hfs, hf0, ht,
      hph, hbt, hsv, hfb, ho₀, ho₁, hs₀, hs₁, hqc, y, eval, hy, hl, hdf, hde, hk₀, hk₁, hff, hfi,
      hsf, hsi, hss, hko⟩
    exact ⟨⟨planes, U, core, map, frame, f, slice, o₀, o₁, hU, h0, hcs, hcd, hm0, hfs, hf0, ht,
      hph, hbt, hsv, hfb, ho₀, ho₁, hs₀, hs₁, hqc, y, eval, hy, hl, hdf, hde, hk₀, hk₁, hff, hfi,
      hsf, hsi, hss, hko⟩⟩
  · rintro ⟨d⟩
    exact ⟨d.planes, d.U, d.core, d.map, d.frame, d.residual, d.slice, d.orbit₀, d.orbit₁,
      d.open_U, d.zero_core, d.core_subset, d.core_dense, d.map_zero, d.residual_smooth,
      d.residual_zero, d.tube, d.physical, d.boundary_tangent, d.state_variation, d.frame_bounds,
      d.orbit₀_physical, d.orbit₁_physical, d.slice₀, d.slice₁, d.quotientChart, d.centre,
      d.evaluation, d.centre_embedding, d.lift, d.hasFDerivAt_residual, d.hasFDerivAt_evaluation,
      d.fixed_orbit₀, d.fixed_orbit₁, d.fixed_fredholm, d.fixed_index, d.sliced_fredholm,
      d.sliced_index, d.sliced_surjective, d.kernel_onto⟩

/-- The derivative of a map restricted to a subspace (abstract helper). -/
theorem hasFDerivAt_comp_subtypeL {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Submodule ℝ X) {f : X → Y} {A : X →L[ℝ] Y}
    (hf : HasFDerivAt f A 0) :
    HasFDerivAt (fun x : S ↦ f x.val) (A.comp S.subtypeL) 0 := by
  change HasFDerivAt (f ∘ S.subtypeL) (A.comp S.subtypeL) (0 : S)
  exact hf.comp (0 : S) S.subtypeL.hasFDerivAt

/-- The derivative along a line of a map differentiable at `0` (abstract helper). -/
theorem hasFDerivAt_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {A : X →L[ℝ] Y}
    (hf : HasFDerivAt f A 0) (v : X) (c : Y) :
    HasFDerivAt (fun t : ℝ ↦ f (t • v) + c) ((1 : ℝ →L[ℝ] ℝ).smulRight (A v)) 0 := by
  have hsm : HasFDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have hf' : HasFDerivAt f A ((fun t : ℝ ↦ t • v) 0) := by
    simpa using hf
  have hc := (hf'.comp (0 : ℝ) hsm).add_const c
  have hD : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = (1 : ℝ →L[ℝ] ℝ).smulRight (A v) := by
    ext
    simp
  rw [hD] at hc
  exact hc

section TopologicalModules

variable {X Y P : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]

/-- **Injectivity of an evaluation on the kernel from the index** (topological modules, elementwise
form): for `A` Fredholm and onto of index `dim P`, with `ev` onto on its kernel, an element of the
kernel with zero evaluation is zero. -/
theorem eq_zero_of_kernel_of_index [FiniteDimensional ℝ P] (A : X →L[ℝ] Y) (ev : X →L[ℝ] P)
    (hF : A.IsFredholm) (hS : Surjective A) (hI : A.index = Module.finrank ℝ P)
    (hk : ∀ v : P, ∃ x : X, A x = 0 ∧ ev x = v) :
    ∀ x : X, A x = 0 → ev x = 0 → x = 0 := by
  have hdim : Module.finrank ℝ A.ker = Module.finrank ℝ P :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq A hS).2 hI
  have : FiniteDimensional ℝ A.ker := hF.finite_ker
  have hsurj : Surjective (ev.domRestrict A.ker) := by
    intro v
    obtain ⟨x, hx, hv⟩ := hk v
    exact ⟨⟨x, hx⟩, hv⟩
  have hinj : Injective (ev.domRestrict A.ker) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (ev.domRestrict A.ker).toLinearMap) hdim).2 hsurj
  intro x hx hev
  have h := hinj (a₁ := ⟨x, hx⟩) (a₂ := 0) (by
    change ev x = ev 0
    rw [hev, map_zero])
  exact congrArg Subtype.val h

end TopologicalModules

namespace EndpointChartData

variable (d : EndpointChartData brane J u p exponent)

/-- **The disc operator**: the full derivative restricted to the marked slice `d.slice.ker`. -/
abbrev operator := (fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL

/-- **The disc evaluation**: the derivative at `0` of the intrinsic evaluation at the mark `1`. -/
abbrev discEvaluation := fderiv ℝ d.evaluation 0

theorem operator_isFredholm :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := d.slice.ker) (F := Lp E exponent μD)
      ((fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL) :=
  d.sliced_fredholm

theorem operator_index :
    ContinuousLinearMap.index (𝕜 := ℝ) (E := d.slice.ker) (F := Lp E exponent μD)
      ((fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL) =
      Module.finrank ℝ brane.modelSpace :=
  d.sliced_index

theorem operator_surjective : Surjective ((fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL) :=
  d.sliced_surjective

/-- The disc operator is the derivative of the actual nonlinear residual on the slice. -/
theorem operator_hasFDerivAt :
    HasFDerivAt (fun x : d.slice.ker ↦ d.residual x.val)
      ((fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL) 0 :=
  hasFDerivAt_comp_subtypeL d.slice.ker d.hasFDerivAt_residual

theorem discEvaluation_hasFDerivAt : HasFDerivAt d.evaluation (fderiv ℝ d.evaluation 0) 0 :=
  d.hasFDerivAt_evaluation

/-- The disc evaluation is onto on the kernel of the disc operator. -/
theorem discEvaluation_kernel_onto :
    ∀ v : brane.modelSpace, ∃ x : d.slice.ker,
      (fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL x = 0 ∧ fderiv ℝ d.evaluation 0 x = v :=
  d.kernel_onto

/-- The disc evaluation is injective on the kernel of the disc operator (elementwise form): the
kernel has dimension `dim L` (onto of index `dim L`) and the evaluation is onto on it. -/
theorem discEvaluation_injective_ker :
    ∀ x : d.slice.ker, (fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL x = 0 →
      fderiv ℝ d.evaluation 0 x = 0 → x = 0 :=
  eq_zero_of_kernel_of_index ((fderiv ℝ d.residual 0).comp d.slice.ker.subtypeL)
    (fderiv ℝ d.evaluation 0) d.sliced_fredholm d.sliced_surjective d.sliced_index d.kernel_onto

theorem one_mem_closedDisc : (1 : ℂ) ∈ Floer.closedDisc := by
  simp [Floer.closedDisc]

/-- The intrinsic evaluation vanishes at `0` when the brane embedding is injective and the
representative takes the point `p` at the mark `1`. -/
theorem evaluation_zero (hinj : Injective brane.embedding) (hp : u.map.val.toFun 1 = p.val) :
    d.evaluation 0 = 0 := by
  obtain ⟨z, hz, -, he⟩ := d.lift 0 (d.core_subset d.zero_core)
  have hzc : z = d.centre := by
    apply hinj
    rw [hz, d.centre_embedding, ← hp]
    exact congrFun d.map_zero 1
  rw [he, hzc, sub_self]

/-- **The disc evaluation reads the tangent vector of the variation at the mark.** For every element
`v` of the marked slice that is the weighted jet of a smooth field `ξ`, the tangent map of the brane
embedding at the base point sends `discEvaluation v` to `(frame 0 1)⁻¹ (ξ 1)`. -/
theorem discEvaluation_reading (hM : IsManifold brane.model 1 brane.carrier)
    (hinj : Injective brane.embedding) (hp : u.map.val.toFun 1 = p.val)
    (hemb : MDifferentiableAt brane.model I brane.embedding d.centre)
    (v : d.slice.ker) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → E × E × E) =ᵐ[μD] jet ξ) :
    mfderiv brane.model I brane.embedding d.centre (d.discEvaluation v) =
      (d.frame 0 1).symm (ξ 1) := by
  let y := d.centre
  let φ := extChartAt brane.model y
  let c₀ : brane.modelSpace := φ y
  let g : ℝ → brane.modelSpace := fun t ↦ d.evaluation (t • v) + c₀
  have hcont : Continuous (fun t : ℝ ↦ (t • v).val) :=
    (continuous_id.smul continuous_const).subtype_val
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (t • v).val ∈ d.U := by
    have h0 : (fun t : ℝ ↦ (t • v).val) 0 ∈ d.U := by
      simpa using d.core_subset d.zero_core
    exact hcont.continuousAt.preimage_mem_nhds (d.open_U.mem_nhds h0)
  have hlift : ∀ᶠ t in 𝓝 (0 : ℝ), (φ.symm (g t) ∈ φ.source ∧ g t ∈ range brane.model) ∧
      d.map (0 + t • v.val) 1 = brane.embedding (φ.symm (g t)) := by
    filter_upwards [hev] with t ht
    obtain ⟨w, hw, hws, he⟩ := d.lift (t • v) ht
    have hgw : g t = φ w := by
      change d.evaluation (t • v) + c₀ = φ w
      rw [he]
      abel
    have hsymm : φ.symm (g t) = w := by
      rw [hgw]
      exact φ.left_inv hws
    refine ⟨⟨hsymm ▸ hws, ?_⟩, ?_⟩
    · rw [hgw]
      exact extChartAt_target_subset_range y (φ.map_source hws)
    · rw [hsymm, hw, zero_add]
      rfl
  have hL := d.state_variation 0 d.zero_core ξ v.val hξ hv 1 one_mem_closedDisc
  have hg : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v)) 0 :=
    hasFDerivAt_line d.hasFDerivAt_evaluation v c₀
  have hg0 : g 0 = c₀ := by
    change d.evaluation ((0 : ℝ) • v) + c₀ = c₀
    rw [zero_smul, d.evaluation_zero hinj hp, zero_add]
  have hgm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, brane.modelSpace) g 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg
  have hS : g ⁻¹' range brane.model ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [hlift] with t ht
    exact ht.1.2
  have := hM
  have hsymm : HasMFDerivWithinAt 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
      (range brane.model) (g 0) (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
        (range brane.model) c₀) := by
    have hmem : c₀ ∈ φ.target := mem_extChartAt_target y
    have hd := (mdifferentiableWithinAt_extChartAt_symm (I := brane.model) hmem).hasMFDerivWithinAt
    rw [hg0]
    exact hd
  have hcomp : HasMFDerivAt 𝓘(ℝ) brane.model (φ.symm ∘ g) 0
      ((mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d.discEvaluation v))) :=
    (HasMFDerivWithinAt.comp (0 : ℝ) hsymm (hgm.hasMFDerivWithinAt (s := g ⁻¹' range brane.model))
      subset_rfl).hasMFDerivAt hS
  have hy : (φ.symm ∘ g) 0 = y := by
    change φ.symm (g 0) = y
    rw [hg0]
    exact φ.left_inv (mem_extChartAt_source y)
  have hembd : HasMFDerivAt brane.model I brane.embedding ((φ.symm ∘ g) 0)
      (mfderiv brane.model I brane.embedding y) := by
    rw [hy]
    exact hemb.hasMFDerivAt
  have hR := hembd.comp (0 : ℝ) hcomp
  have hL' : HasMFDerivAt 𝓘(ℝ) I (brane.embedding ∘ (φ.symm ∘ g)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame 0 1).symm (ξ 1))) := by
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hlift] with t ht
    exact ht.2.symm
  have huniq := hL'.mfderiv.symm.trans hR.mfderiv
  have happ : (1 : ℝ) • (d.frame 0 1).symm (ξ 1) =
      mfderiv brane.model I brane.embedding y
        (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
          ((1 : ℝ) • d.discEvaluation v)) := DFunLike.congr_fun huniq 1
  have hid : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀ =
      ContinuousLinearMap.id ℝ _ := mfderivWithin_range_extChartAt_symm
  have h2 : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
      ((1 : ℝ) • d.discEvaluation v) = d.discEvaluation v := by
    rw [hid]
    exact one_smul ℝ _
  rw [h2] at happ
  exact ((one_smul ℝ _).symm.trans happ).symm

end EndpointChartData

end JainFirst.Unconditional.DiscRightInverse
