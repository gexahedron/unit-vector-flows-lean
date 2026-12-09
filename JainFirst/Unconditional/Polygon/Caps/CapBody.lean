module

public import JainFirst.Unconditional.Polygon.Caps.CapOperator
public import JainFirst.Unconditional.Polygon.Caps.CapTransfer
public import JainFirst.NativeInterface.GraphPolygonBodyParametrix

/-!
# Local body parametrices of the cap operators (Seidel (8.15)–(8.18))

The compact body of a once-punctured cap `d` (`Domain 0`) is covered by finitely many windows, each
carrying the exact local parametrix of the cap row operator `capRowOperator S d F J`
(`(a, b, c) ↦ c − J b`, constant `J = c.principal 0`, the row form of `D_{H,λ}` of Seidel §11g):

* interior windows: the generic interior patch construction of the project
  (`InteriorPatch.exists_compactParametrixMaps`) on the cap itself;
* boundary windows: the boundary patches of the project need two punctures, so they are taken on a
  refinement `d'` of the cap (`DomainRefinement`, an added puncture `ζ'` far in the cap end) and moved
  to the cap completion by the inclusion `refinementInclusion` and the cutoff transfer
  `cutoffTransfer` (multiplication by a scalar `η` equal to one on an open set `O` containing every
  boundary window and vanishing near `ζ'`). Because `η = 1` near the support of the read
  coefficients, the transferred maps have the same commutators and composition identities.

The frames on the boundary come from smooth spanning fields of the cap planes
(`exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on`).

* `exists_capBodyLocalModels`: for a compact `K ⊆ d.surface ∩ O` and a smooth weight `β` supported
  in `K`, finitely many transverse strip models with read/write maps, compact commutators with the
  cap row operator, and weights `ρ_j` with `LX ∘ RX = ρ_j` (value slot), `LY ∘ RY = ρ_j`, and
  `∑ ρ_j = β` on the surface.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.PolygonBodyLocalization
  JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "ModelOp[" c "]" =>
  stripConstantPrincipal (StripTransverseModel.principal c 0) 0 (StripTransverseModel.planes c) 4

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

section Model

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem capModelOp_ae (c : StripTransverseModel V) (v : StripW1p 0 c.planes 4) :
    (ModelOp[c] v : Point → V) =ᵐ[μStrip] fun q ↦
      stripCRJetCoefficient (c.principal 0) 0 (v.val q) := by
  simpa only [stripCRJetCoefficient_apply, zero_apply, add_zero] using
    stripConstantPrincipal_ae (c.principal 0) 0 c.planes 4 v

theorem capModelOp_isInvertible (c : StripTransverseModel V) : ModelOp[c].IsInvertible := by
  obtain ⟨ε, hε, hInv⟩ := c.exists_smallWeight_isInvertible
  exact hInv 0 (by simpa only [abs_zero] using hε)

theorem principal_mul_self (c : StripTransverseModel V) :
    c.principal 0 * c.principal 0 = -1 :=
  c.complexStructure.toContinuousLinearMap_mul_self

end Model

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : SobolevData} {d : Domain 0} {F : Fin 1 → ℂ → Submodule ℝ V} (c : StripTransverseModel V)

local notation "Jc" => StripTransverseModel.principal c 0
local notation "Jf" => (fun _ : ℂ ↦ StripTransverseModel.principal c 0)
local notation "Jst" => (fun _ : Point ↦ StripTransverseModel.complexStructure c)
local notation "W" => PolygonW1p S d F 4
local notation "Y" => PolygonLp (V := V) S 4
local notation "Ym" => Lp V 4 μStrip
local notation "D" => capRowOperator S d F (StripTransverseModel.principal c 0)

/-- The planes read along the two edges of a boundary patch of a refinement. -/
@[expose] def capPatchPlanes (F : Fin 1 → ℂ → Submodule ℝ V) {d' : Domain 1} {j : Fin 2}
    (P : BoundaryPatch d' j) : Bool → ℝ → Submodule ℝ V :=
  fun b s ↦ F 0 (P.chart (s, if b then 1 else 0))

/-- The constant planes of the refinement. -/
abbrev refinedPlanes (F : Fin 1 → ℂ → Submodule ℝ V) : Fin 2 → ℂ → Submodule ℝ V := fun _ ↦ F 0

theorem fin_one_eq_zero' (i : Fin (0 + 1)) : i = 0 := Fin.ext (by have := i.isLt; omega)

omit [FiniteDimensional ℝ V] in
theorem side_zero_of_refinement {d' : Domain 1}
    (h : DomainRefinement d d' F (refinedPlanes F)) {j : Fin 2} {z : ℂ} (hz : z ∈ d'.side j) :
    z ∈ d.side 0 := by
  obtain ⟨i, hi⟩ := exists_side_of_mem d (h.surface (side_subset_surface' d' j hz))
    (side_subset_discBoundary d' j hz)
  rwa [fin_one_eq_zero' i] at hi

omit [FiniteDimensional ℝ V] in
theorem refinedPlanes_refinement {d' : Domain 1} (hsurf : d'.surface ⊆ d.surface) :
    DomainRefinement d d' F (refinedPlanes F) :=
  ⟨hsurf, fun i _ _ _ _ ↦ by rw [fin_one_eq_zero' i]⟩

/-- Validity of the norm data passes to a refinement. -/
theorem sobolevData_valid_refine {d' : Domain 1} (hS : S.Valid d) (hsurf : d'.surface ⊆ d.surface) :
    S.Valid d' :=
  ⟨hS.1.mono hsurf, hS.2.1.mono hsurf, hS.2.2.1.mono hsurf, hS.2.2.2.1.mono hsurf, hS.2.2.2.2.1,
    fun z hz ↦ hS.2.2.2.2.2 z (hsurf hz)⟩


section Frames

variable {d' : Domain 1}

/-- **A boundary frame of the cap planes** in a boundary patch of a refinement: the cap planes along
the patch edge are spanned by smooth fields and Lagrangian for `c.form`, so the generic local
boundary frame exists around the patch centre. -/
theorem exists_capBoundaryCoreFrame (h : DomainRefinement d d' F (refinedPlanes F))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {j : Fin 2} (P : BoundaryPatch d' j) :
    ∃ Fr : StripTransverseLocalFrame (capPatchPlanes F P) (stripAlmostComplexPrincipal Jst) 0,
      (0, 0) ∈ Fr.region ∧ Fr.region ⊆ P.modelWindow := by
  have hx : ((0, 0) : Point) ∈ P.modelWindow := by
    change Complex.equivRealProdCLM.symm (0 : Point) + (P.anchor : ℂ) ∈
      ball (P.anchor : ℂ) P.radius
    simpa only [map_zero, zero_add] using mem_ball_self P.radius_pos
  let I : Set ℝ := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' P.modelWindow
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ (s, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  have hI : IsOpen I := P.isOpen_modelWindow.preimage hg.continuous
  have hγ : ContDiffOn ℝ ∞ (fun s : ℝ ↦ P.chart (s, 0)) I :=
    (show ContDiffOn ℝ ∞ P.chart P.modelWindow from
      fun q hq ↦ (P.chart_contDiffAt hq).contDiffWithinAt).comp hg.contDiffOn (fun _ hs ↦ hs)
  have hside (s : ℝ) (hs : s ∈ I) : P.chart (s, 0) ∈ d.side 0 :=
    side_zero_of_refinement h (P.chart_mapsTo_side hs)
  have hL (s : ℝ) (hs : s ∈ I) : c.form.IsLagrangian (capPatchPlanes F P false s) :=
    hLag _ (hside s hs)
  have hq (k : Fin m) : ContDiffOn ℝ ∞ (fun s ↦ v k (P.chart (s, 0))) I :=
    (hv k).comp hγ (fun s hs ↦ side_subset_surface' d 0 (hside s hs))
  have hSpan (s : ℝ) (hs : s ∈ I) :
      Submodule.span ℝ (range fun k ↦ v k (P.chart (s, 0))) = capPatchPlanes F P false s :=
    hvF _ (hside s hs)
  have hJC : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal Jst) (P.modelWindow ∩ closedStrip) :=
    contDiffOn_const
  obtain ⟨Fr, hFc, hFx⟩ := exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on
    (StripTransverseModel.orthogonalCore c.compatible (hL 0 hx)) c.form (capPatchPlanes F P)
    Jst false 0 P.isOpen_modelWindow hx hJC hI hx c.compatible hL
    (fun s k ↦ v k (P.chart (s, 0))) hq hSpan (le_refl 0)
  exact ⟨Fr.restrict (Fr.region ∩ P.modelWindow)
    (Fr.regionOpen.inter P.isOpen_modelWindow) inter_subset_left,
    ⟨hFx, hx⟩, inter_subset_right⟩

end Frames

section Coefficients

variable {n : ℕ} {e : Domain n} {i : Fin (n + 1)}

omit [FiniteDimensional ℝ V] in
/-- `BoundaryPatch.exists_compactFrameCoefficients` retaining that the read coefficient is
supported in the frame region. -/
theorem exists_patchFrameCoefficients [FiniteDimensional ℝ V]
    (P : BoundaryPatch e i) (L : Bool → ℝ → Submodule ℝ V) (J : ℂ → V →L[ℝ] V) {κ : ℝ}
    (Fr : StripTransverseLocalFrame L (fun q ↦ J (P.chart q)) κ)
    (hF : Fr.region ⊆ P.modelWindow) {K U : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ e.surface) (hU : closure U ⊆ P.physicalWindow)
    (hInv : MapsTo P.inverse (closure U) Fr.region) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β e.surface)
    (hβK : ∀ z ∈ e.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (A B : Point → V →L[ℝ] V) (η : Point → ℝ),
      ContDiffOn ℝ ∞ A closedStrip ∧ tsupport A ⊆ Fr.region ∧
      (∀ q ∈ P.modelSurface, ∀ v, Fr.model.principal 0 (A q v) = A q (J (P.chart q) v)) ∧
      (∀ s, (s,0) ∈ P.modelWindow → MapsTo (A (s,0)) (L false s) (Fr.model.planes false s)) ∧
      ContDiffOn ℝ ∞ B closedStrip ∧ tsupport B ⊆ P.modelWindow ∧
      (∀ q ∈ P.modelSurface, ∀ v, J (P.chart q) (B q v) = B q (Fr.model.principal 0 v)) ∧
      (∀ s, (s,0) ∈ P.modelWindow → MapsTo (B (s,0)) (Fr.model.planes false s) (L false s)) ∧
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ P.modelWindow ∧
      (∀ q ∈ tsupport A, η =ᶠ[𝓝 q] fun _ ↦ 1) ∧
      (∀ z ∈ P.physicalWindow ∩ e.surface, ∀ v,
        B (P.inverse z) (A (P.inverse z) v) = (β z * ρ z) • v) := by
  have hKU : K ∩ tsupport ρ ⊆ P.chart '' (Fr.region ∩ closedStrip) := by
    intro z hz
    have hzU : z ∈ closure U := subset_closure (hρU hz.2)
    have hzS : z ∈ e.surface := hKS hz.1
    have hq := P.inverse_mapsTo_surface (show z ∈ P.physicalWindow ∩ e.surface from ⟨hU hzU, hzS⟩)
    exact ⟨P.inverse z, ⟨hInv hzU, hq.2⟩, P.chart_inverse hzS⟩
  have hActive : ∀ z ∈ e.surface, β z * ρ z ≠ 0 → z ∈ K ∩ tsupport ρ :=
    fun z hz h ↦ ⟨hβK z hz (mul_ne_zero_iff.mp h).1, subset_tsupport ρ (mul_ne_zero_iff.mp h).2⟩
  obtain ⟨χ, hχ, hχc, hχF, hχEq⟩ := P.exists_modelWeight_of_compact Fr.regionOpen hF
    (hK.inter_right (isClosed_tsupport ρ)) hKU (hβ.mul hρ.contDiffOn) hActive
  obtain ⟨C⟩ := Fr.nonempty_compactCutoff hχc hχF
  refine ⟨C.read, C.write, C.guard, C.read_contDiffOn hχ, C.read_tsupport_subset,
    ?_, ?_, C.write_contDiffOn, C.write_tsupport_subset.trans hF, ?_, ?_,
    C.guardSmooth, C.guardSupport.trans hF, fun q hq ↦ C.guard_one_near_read hq, ?_⟩
  · intro q hq v
    simpa only [StripTransverseModel.principal] using C.read_intertwines hq.2 v
  · intro s _
    simpa only [StripTransverseModel.planes_false] using (C.read_preserves_trace s).1
  · intro q hq v
    simpa only [StripTransverseModel.principal] using C.write_intertwines hq.2 v
  · intro s _
    simpa only [StripTransverseModel.planes_false] using (C.write_preserves_trace s).1
  · intro z hz v
    have hq := P.inverse_mapsTo_surface hz
    rw [C.write_read hq.2, hχEq hq, Function.comp_apply, P.chart_inverse hz.2]

end Coefficients

section Parametrices

variable {d' : Domain 1}

omit [FiniteDimensional ℝ V] in
theorem capRowOperator_comp_refinementInclusion (h : DomainRefinement d d' F (refinedPlanes F))
    (J : V →L[ℝ] V) :
    (capRowOperator S d F J).comp (refinementInclusion h) =
      capRowOperator S d' (refinedPlanes F) J := by
  ext1 x
  rfl

/-- **The local parametrix of a boundary window**, built on the refinement and transferred to the
cap completion. -/
theorem exists_capBoundaryParametrixMaps (hS : S.Valid d)
    (hsecond : ∀ z, S.second z = Complex.I * S.first z)
    (h : DomainRefinement d d' F (refinedPlanes F))
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {Cη : ℝ}
    (hηC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ Cη)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η)
    {O : Set ℂ} (hηO : ∀ z ∈ O, η =ᶠ[𝓝 z] fun _ ↦ 1)
    {j : Fin 2} (P : BoundaryPatch d' j)
    (Fr : StripTransverseLocalFrame (capPatchPlanes F P) (stripAlmostComplexPrincipal Jst) 0)
    (hF : Fr.region ⊆ P.modelWindow) (hFO : MapsTo P.chart Fr.region O)
    {U K : Set ℂ} (hU : closure U ⊆ P.physicalWindow)
    (hInv : MapsTo P.inverse (closure U) Fr.region)
    (hK : IsCompact K) (hKS : K ⊆ d'.surface) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β d.surface) (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (e : StripW1p 0 Fr.model.planes 4 ≃L[ℝ] Ym) (RX : W →L[ℝ] StripW1p 0 Fr.model.planes 4)
      (LX : StripW1p 0 Fr.model.planes 4 →L[ℝ] W) (RY : Y →L[ℝ] Ym) (LY : Ym →L[ℝ] Y),
      e.toContinuousLinearMap = ModelOp[Fr.model] ∧
      IsCompactOperator (e.toContinuousLinearMap.comp RX - RY.comp D) ∧
      IsCompactOperator ((D).comp LX - LY.comp e.toContinuousLinearMap) ∧
      (∀ x : W, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
        fun z ↦ (β z * ρ z) • (x.val z).1) ∧
      ∀ y : Y, (LY (RY y) : ℂ → V) =ᵐ[S.measure] fun z ↦ (β z * ρ z) • y z := by
  classical
  have hS' : S.Valid d' := sobolevData_valid_refine hS h.surface
  have hβ' : ContDiffOn ℝ ∞ β d'.surface := hβ.mono h.surface
  have hβK' : ∀ z ∈ d'.surface, β z ≠ 0 → z ∈ K := fun z hz hb ↦ hβK z (h.surface hz) hb
  obtain ⟨A, B, ηm, hA, hASupp, hAInt, hTrA, hB, hBSupp, hBInt, hTrB, hηm, hηmSupp, hGuard,
    hProd⟩ := exists_patchFrameCoefficients P (capPatchPlanes F P) Jf Fr hF hK hKS hU hInv
      hβ' hβK' hρ hρU
  have hASupp' : tsupport A ⊆ P.modelWindow := hASupp.trans hF
  have hTraceA : ∀ s, (s, 0) ∈ P.modelWindow →
      MapsTo (A (s, 0)) (refinedPlanes F j (P.chart (s, 0))) (Fr.model.planes false s) := by
    intro s hs
    simpa only [capPatchPlanes, ite_false, Bool.false_eq_true] using hTrA s hs
  have hTraceB : ∀ s, (s, 0) ∈ P.modelWindow →
      MapsTo (B (s, 0)) (Fr.model.planes false s) (refinedPlanes F j (P.chart (s, 0))) := by
    intro s hs
    simpa only [capPatchPlanes, ite_false, Bool.false_eq_true] using hTrB s hs
  obtain ⟨RX', hRX'⟩ := P.exists_readW1p (p := (4 : ℝ≥0∞)) A hA hASupp' hS' (refinedPlanes F)
    Fr.model.planes hTraceA
  obtain ⟨LX', hLX'⟩ := P.exists_writeW1p (p := (4 : ℝ≥0∞)) B hB hBSupp hS' (refinedPlanes F)
    Fr.model.planes hTraceB
  have hJf : ContDiffOn ℝ ∞ Jf d'.surface := contDiffOn_const
  have hJf₂ : ∀ z ∈ d'.surface, (Jf) z * (Jf) z = -1 := fun _ _ ↦ principal_mul_self c
  obtain ⟨RY, LY, hRY, hLY, hYComp⟩ := P.exists_targetReadWrite (p := (4 : ℝ≥0∞)) hS'
    (fun q ↦ bodyTargetReadFactor S Jf (P.chart q) (P.chartDilation q) (A q))
    (fun z ↦ bodyTargetWriteFactor S Jf z (P.chartDilation (P.inverse z)) (B (P.inverse z)))
    (P.targetReadFactor_contDiffOn hS' hJf hJf₂ A hA).continuousOn
    (P.targetWriteFactor_contDiffOn hS' hJf B hB).continuousOn
  let D' := capRowOperator S d' (refinedPlanes F) Jc
  have hD' : ∀ x, (D' x : ℂ → V) =ᵐ[S.measure] fun z ↦
      nativeBodyJetRow (polygonPartnerCoordinates S d' d' id id z) ((Jf) z)
        ((fun _ : ℂ ↦ (0 : V →L[ℝ] V)) z) (x.val z) :=
    capRowOperator_nativeBodyRow hS' hsecond Jc
  have hRead := P.isCompactOperator_read_commutator (p := (4 : ℝ≥0)) (refinedPlanes F)
    Fr.model.planes (Fr.model.principal 0) 0 D' ModelOp[Fr.model] (by norm_num) hS'
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hJf hJf₂ contDiffOn_const hD' (capModelOp_ae Fr.model)
    A hA hAInt ηm hηm hηmSupp (fun q _ hq ↦ (hGuard q hq).self_of_nhds) RX' RY hRX' hRY
  have hWrite := P.isCompactOperator_write_commutator (p := (4 : ℝ≥0)) (refinedPlanes F)
    Fr.model.planes (Fr.model.principal 0) 0 D' ModelOp[Fr.model] (by norm_num) hS'
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hJf hJf₂ contDiffOn_const (principal_mul_self Fr.model) hD'
    (capModelOp_ae Fr.model) B hB hBInt LX' LY hLX' hLY
  let T := cutoffTransfer h hS hη hηC hη0
  let ι := refinementInclusion (S := S) h
  have hDι : (D).comp ι = D' := capRowOperator_comp_refinementInclusion h Jc
  obtain ⟨c0, -, hBound⟩ := P.exists_readMeasureBound hS'
  have hQ : QuasiMeasurePreserving P.chart ((μStrip).restrict P.modelInterior) S.measure :=
    ⟨P.chart_measurable.aemeasurable, Measure.absolutelyContinuous_of_le_smul hBound⟩
  have hRYeq : RY.comp (D'.comp T) = RY.comp D := by
    ext1 x
    apply Lp.ext
    have hEq : ∀ᵐ z ∂S.measure, (D' (T x) : ℂ → V) z =
        capRowSymbol Jc (cutoffJetSymbol S η z (x.val z)) ∧
        (D x : ℂ → V) z = capRowSymbol Jc (x.val z) := by
      filter_upwards [capRowOperator_ae Jc (T x), cutoffTransfer_ae h hS hη hηC hη0 x,
        capRowOperator_ae Jc x] with z h1 h2 h3
      exact ⟨h1.trans (by rw [h2]), h3⟩
    have hPull := (ae_restrict_iff' P.isOpen_modelInterior.measurableSet).1
      (hQ.tendsto_ae.eventually hEq)
    filter_upwards [hRY (D' (T x)), hRY (D x), hPull] with q h1 h2 h3
    change (RY (D' (T x)) : Point → V) q = (RY (D x) : Point → V) q
    rw [h1, h2]
    by_cases hq : q ∈ P.modelInterior
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      obtain ⟨e1, e2⟩ := h3 hq
      by_cases hAq : A q = 0
      · simp [bodyTargetReadFactor, hAq]
      · have hqF : q ∈ Fr.region := hASupp (subset_tsupport A hAq)
        rw [e1, e2, cutoffJetSymbol_eq_id_of_eventuallyEq (hηO _ (hFO hqF))]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  have hInComp : IsCompactOperator (ModelOp[Fr.model].comp (RX'.comp T) - RY.comp D) := by
    have hEq : ModelOp[Fr.model].comp (RX'.comp T) - RY.comp D =
        (ModelOp[Fr.model].comp RX' - RY.comp D').comp T := by
      rw [← hRYeq, ContinuousLinearMap.sub_comp]
      rfl
    rw [hEq]
    exact hRead.comp_clm T
  have hOutComp : IsCompactOperator ((D).comp (ι.comp LX') - LY.comp ModelOp[Fr.model]) := by
    rw [← ContinuousLinearMap.comp_assoc, hDι]
    exact hWrite
  have hρzero : ∀ z ∈ openDisc, z ∉ P.physicalInterior → ρ z = 0 := by
    intro z hzO hz
    by_contra hne
    exact hz ⟨hU (subset_closure (hρU (subset_tsupport ρ hne))), hzO⟩
  have hVal (x : W) : (fun z ↦ ((ι (LX' (RX' (T x)))).val z).1) =ᵐ[S.measure]
      fun z ↦ (β z * ρ z) • (x.val z).1 := by
    filter_upwards [P.write_read_value_ae hS' (refinedPlanes F) Fr.model.planes A B RX' LX' hRX'
      hLX' (T x), cutoffTransfer_ae h hS hη hηC hη0 x, ae_mem_polygonOpenDisc S]
      with z h1 h2 hzO
    change ((LX' (RX' (T x))).val z).1 = _
    rw [h1]
    by_cases hz : z ∈ P.physicalInterior
    · have hzs : z ∈ d'.surface := DiscBoundaryExpansion.openDisc_subset_surface d' hz.2
      rw [indicator_of_mem hz, hProd z ⟨hz.1, hzs⟩, h2, cutoffJetSymbol_apply]
      by_cases hρz : ρ z = 0
      · simp [hρz]
      · have hzU : z ∈ closure U := subset_closure (hρU (subset_tsupport ρ hρz))
        have hzO' : z ∈ O := by
          rw [← P.chart_inverse hzs]
          exact hFO (hInv hzU)
        simp only
        rw [(hηO z hzO').self_of_nhds, one_smul]
    · rw [indicator_of_notMem hz, hρzero z hzO hz]
      simp
  have hY (y : Y) : (LY (RY y) : ℂ → V) =ᵐ[S.measure] fun z ↦ (β z * ρ z) • y z := by
    filter_upwards [hYComp y, ae_mem_polygonOpenDisc S] with z hz hzO
    by_cases hzW : z ∈ P.physicalInterior
    · have hzS := DiscBoundaryExpansion.openDisc_subset_surface d' hzW.2
      have hC := P.chart_inverse hzS
      have hDil := P.chartDilation_ne_zero (P.inverse_mapsTo_interior hzW).1
      rw [indicator_of_mem hzW, hC] at hz
      exact hz.trans (bodyTargetFactors_comp_apply hS' hzS (hJf₂ z hzS) hDil _ _
        (hProd z ⟨hzW.1, hzS⟩) (y z))
    · rw [indicator_of_notMem hzW] at hz
      rw [hz, hρzero z hzO hzW]
      simp
  obtain ⟨eq, he⟩ := capModelOp_isInvertible Fr.model
  refine ⟨eq, RX'.comp T, ι.comp LX', RY, LY, he, ?_, ?_, hVal, hY⟩
  · rw [he]
    exact hInComp
  · rw [he]
    exact hOutComp

/-- **The local parametrix of an interior window** of the cap. -/
theorem exists_capInteriorParametrixMaps (hS : S.Valid d)
    (hsecond : ∀ z, S.second z = Complex.I * S.first z) (P : InteriorPatch)
    (Fr : StripTransverseLocalFrame (fun _ _ ↦ (⊤ : Submodule ℝ V))
      (stripAlmostComplexPrincipal Jst) 0)
    (hF : Fr.region ⊆ P.model) {U K : Set ℂ} (hUP : closure U ⊆ (P.physical : Set ℂ))
    (hInv : MapsTo P.chart.symm (closure U) Fr.region) (hK : IsCompact K) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β d.surface) (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (e : StripW1p 0 Fr.model.planes 4 ≃L[ℝ] Ym) (RX : W →L[ℝ] StripW1p 0 Fr.model.planes 4)
      (LX : StripW1p 0 Fr.model.planes 4 →L[ℝ] W) (RY : Y →L[ℝ] Ym) (LY : Ym →L[ℝ] Y),
      e.toContinuousLinearMap = ModelOp[Fr.model] ∧
      IsCompactOperator (e.toContinuousLinearMap.comp RX - RY.comp D) ∧
      IsCompactOperator ((D).comp LX - LY.comp e.toContinuousLinearMap) ∧
      (∀ x : W, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
        fun z ↦ (β z * ρ z) • (x.val z).1) ∧
      ∀ y : Y, (LY (RY y) : ℂ → V) =ᵐ[S.measure] fun z ↦ (β z * ρ z) • y z := by
  obtain ⟨a, b, ηm, ha, haS, haJ, hb, hbS, hbJ, hη, hηS, hηOne, hProd, -, -, -⟩ :=
    P.exists_compactFrameCoefficients d _ Jf Fr hF hK hInv hβ hβK hρ hρU
  obtain ⟨RX, LX, RY, LY, hRead, hWrite, hX, hY⟩ :=
    InteriorPatch.exists_compactParametrixMaps (p := (4 : ℝ≥0)) F Fr.model.planes
      (Fr.model.principal 0) 0 D ModelOp[Fr.model] P (by norm_num) hS
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) contDiffOn_const (fun _ _ ↦ principal_mul_self c)
      contDiffOn_const (principal_mul_self Fr.model) (capRowOperator_nativeBodyRow hS hsecond Jc)
      (capModelOp_ae Fr.model) a ha haS haJ b hb hbS hbJ ηm hη hηS
      (fun q _ hq ↦ (hηOne q hq).self_of_nhds) (fun z ↦ β z * ρ z) hProd
  have hρzero : ∀ z, z ∉ (P.physical : Set ℂ) → ρ z = 0 := by
    intro z hz
    by_contra hne
    exact hz (hUP (subset_closure (hρU (subset_tsupport ρ hne))))
  obtain ⟨eq, he⟩ := capModelOp_isInvertible Fr.model
  refine ⟨eq, RX, LX, RY, LY, he, by rw [he]; exact hRead, by rw [he]; exact hWrite, ?_, ?_⟩
  · intro x
    filter_upwards [hX x] with z hz
    refine hz.trans ?_
    by_cases hzP : z ∈ (P.physical : Set ℂ)
    · rw [indicator_of_mem hzP]
    · rw [indicator_of_notMem hzP, hρzero z hzP]
      simp
  · intro y
    filter_upwards [hY y] with z hz
    refine hz.trans ?_
    by_cases hzP : z ∈ (P.physical : Set ℂ)
    · rw [indicator_of_mem hzP]
    · rw [indicator_of_notMem hzP, hρzero z hzP]
      simp

end Parametrices

section Cover

variable {d' : Domain 1}

variable (F d') in
/-- **A body window of the cap**: an interior patch of the cap, or a boundary patch of the refinement
whose frame region is carried into `O` by the chart. -/
def CapBodyWindow (O U : Set ℂ) : Prop :=
  (∃ (P : InteriorPatch) (Fr : StripTransverseLocalFrame (fun _ _ ↦ (⊤ : Submodule ℝ V))
      (stripAlmostComplexPrincipal Jst) 0),
    Fr.region ⊆ P.model ∧ closure U ⊆ (P.physical : Set ℂ) ∧
      MapsTo P.chart.symm (closure U) Fr.region) ∨
  (∃ (j : Fin 2) (P : BoundaryPatch d' j)
      (Fr : StripTransverseLocalFrame (capPatchPlanes F P) (stripAlmostComplexPrincipal Jst) 0),
    Fr.region ⊆ P.modelWindow ∧ MapsTo P.chart Fr.region O ∧ closure U ⊆ P.physicalWindow ∧
      MapsTo P.inverse (closure U) Fr.region)

/-- Every point of the cap surface in `O` lies in a body window. -/
theorem exists_capBodyWindow (h : DomainRefinement d d' F (refinedPlanes F))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {O : Set ℂ} (hO : IsOpen O) (hOd' : ∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface)
    {z : ℂ} (hz : z ∈ d.surface) (hzO : z ∈ O) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ IsCompact (closure U) ∧ CapBodyWindow F c d' O U := by
  by_cases hzi : z ∈ openDisc
  · obtain ⟨P, hP⟩ := InteriorPatch.exists_center hzi
    obtain ⟨Fr, hFx, hFr⟩ := P.exists_compatible_coreFrame (d := d) c.form c.lowerPlane
      c.lowerLagrangian (fun _ ↦ c.complexStructure) contDiffOn_const (fun _ _ ↦ c.compatible)
    have hzP : z ∈ P.physical := hP ▸ P.center_mem_physical
    have hInv : P.chart.symm z = (0, 1 / 2) := by simp [P.chart_symm_apply, hP]
    obtain ⟨U, hU, hzU, hK, hUP, hUW⟩ := P.exists_physical_frameWindow Fr.regionOpen hzP
      (show P.chart.symm z ∈ Fr.region from hInv.symm ▸ hFx)
    exact ⟨U, hU, hzU, hK, Or.inl ⟨P, Fr, hFr, hUP, hUW⟩⟩
  · have hzB : z ∈ discBoundary :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hz.1) (le_of_not_gt (mt mem_ball.2 hzi)))
    have hzd' := hOd' z hz hzO
    obtain ⟨j, hj⟩ := exists_side_of_mem d' hzd' hzB
    obtain ⟨P, hP⟩ := BoundaryPatch.exists_at (by norm_num : 1 ≤ 1) hj
    obtain ⟨Fr, hFx, hFr⟩ := exists_capBoundaryCoreFrame c h hLag v hv hvF P
    have hCoord : P.halfPlaneCoord (0, 0) = (P.anchor : ℂ) := by
      change Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) + (P.anchor : ℂ) = _
      rw [map_zero, zero_add]
    have hChart : P.chart (0, 0) = z := by
      change V2.MarkedAffineSplice.fromOutputHalfPlane d' (P.halfPlaneCoord (0, 0)) = z
      rw [hCoord]
      exact hP
    have hInv : P.inverse z = (0, 0) := by
      rw [← hChart]
      exact P.inverse_chart (by norm_num)
    have hzP : z ∈ P.physicalWindow := by
      change V2.MarkedAffineSplice.outputHalfPlaneCoordinate d' z ∈ ball (P.anchor : ℂ) P.radius
      rw [← P.halfPlaneCoord_inverse, hInv, hCoord]
      exact mem_ball_self P.radius_pos
    have hRo : IsOpen (P.modelWindow ∩ P.chart ⁻¹' O) :=
      ContinuousOn.isOpen_inter_preimage
        (fun q hq ↦ (P.chart_contDiffAt hq).continuousAt.continuousWithinAt)
        P.isOpen_modelWindow hO
    let Fr' := Fr.restrict (Fr.region ∩ (P.modelWindow ∩ P.chart ⁻¹' O))
      (Fr.regionOpen.inter hRo) inter_subset_left
    have hFx' : P.inverse z ∈ Fr'.region := by
      rw [hInv]
      refine ⟨hFx, hFr hFx, ?_⟩
      change P.chart (0, 0) ∈ O
      rw [hChart]
      exact hzO
    obtain ⟨U, hU, hzU, hK, hUP, hUW⟩ := P.exists_physical_frameWindow Fr'.regionOpen hzd' hzP hFx'
    exact ⟨U, hU, hzU, hK, Or.inr ⟨j, P, Fr', fun q hq ↦ hFr hq.1, fun q hq ↦ hq.2.2, hUP, hUW⟩⟩

/-- Compactness selects finitely many body windows with a smooth partition of unity on `K`. -/
theorem exists_finite_capBodyCover (h : DomainRefinement d d' F (refinedPlanes F))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {O : Set ℂ} (hO : IsOpen O) (hOd' : ∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) (hKO : K ⊆ O) :
    ∃ (Fs : Finset K) (U : K → Set ℂ) (ρ : Fs → ℂ → ℝ),
      (∀ i : Fs, IsOpen (U i) ∧ IsCompact (closure (U i)) ∧ CapBodyWindow F c d' O (U i)) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ tsupport (ρ i) ⊆ U i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) := by
  classical
  choose U hU hzU hCompact hWin using fun z : K ↦
    exists_capBodyWindow c h hLag v hv hvF hO hOd' (hKd z.property) (hKO z.property)
  have hCover : K ⊆ ⋃ i : K, U i := fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨Fs, ρ, -, hρ, -, hSum, -⟩ :=
    JainFirst.Analysis.exists_finite_compact_partition_with_guard_neighborhood hK U hU hCover
  exact ⟨Fs, U, ρ, fun i ↦ ⟨hU i, hCompact i, hWin i⟩, fun i ↦ ⟨(hρ i).1, (hρ i).2.2⟩, hSum⟩

/-- **The body local models of the cap row operator.** For a compact `K` of the cap surface inside
`O` and a smooth weight `β` supported in `K`, finitely many invertible zero-weight transverse strip
models with read/write maps, compact commutators with the cap row operator, and the exact value and
target identities with weights `ρ_j`, `∑ ρ_j = β` on the surface. -/
theorem exists_capBodyLocalModels (hS : S.Valid d)
    (hsecond : ∀ z, S.second z = Complex.I * S.first z)
    (h : DomainRefinement d d' F (refinedPlanes F))
    (hLag : ∀ z ∈ d.side 0, c.form.IsLagrangian (F 0 z))
    {m : ℕ} (v : Fin m → ℂ → V) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) d.surface)
    (hvF : ∀ z ∈ d.side 0, Submodule.span ℝ (range fun k ↦ v k z) = F 0 z)
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {Cη : ℝ}
    (hηC : ∀ z ∈ openDisc, |η z| + ‖fderiv ℝ η z‖ * (‖S.first z‖ + ‖S.second z‖) ≤ Cη)
    (hη0 : ∀ z ∈ d.surface, z ∉ d'.surface → z ∉ tsupport η)
    {O : Set ℂ} (hO : IsOpen O) (hηO : ∀ z ∈ O, η =ᶠ[𝓝 z] fun _ ↦ 1)
    (hOd' : ∀ z ∈ d.surface, z ∈ O → z ∈ d'.surface)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) (hKO : K ⊆ O)
    {β : ℂ → ℝ} (hβ : ContDiffOn ℝ ∞ β d.surface) (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K) :
    ∃ (ι : Type) (_ : Fintype ι) (cj : ι → StripTransverseModel V)
      (e : ∀ j, StripW1p 0 (cj j).planes 4 ≃L[ℝ] Ym)
      (RX : ∀ j, W →L[ℝ] StripW1p 0 (cj j).planes 4)
      (LX : ∀ j, StripW1p 0 (cj j).planes 4 →L[ℝ] W)
      (RY : ∀ _ : ι, Y →L[ℝ] Ym) (LY : ∀ _ : ι, Ym →L[ℝ] Y) (ρ : ι → ℂ → ℝ),
      (∀ j, IsCompactOperator ((e j).toContinuousLinearMap.comp (RX j) - (RY j).comp D)) ∧
      (∀ j, IsCompactOperator ((D).comp (LX j) - (LY j).comp (e j).toContinuousLinearMap)) ∧
      (∀ j (x : W), (fun z ↦ ((LX j (RX j x)).val z).1) =ᵐ[S.measure]
        fun z ↦ ρ j z • (x.val z).1) ∧
      (∀ j (y : Y), (LY j (RY j y) : ℂ → V) =ᵐ[S.measure] fun z ↦ ρ j z • y z) ∧
      ∀ z ∈ d.surface, ∑ j, ρ j z = β z := by
  classical
  obtain ⟨Fs, U, ρ, hWin, hρ, hSum⟩ :=
    exists_finite_capBodyCover c h hLag v hv hvF hO hOd' hK hKd hKO
  have hKd' : K ⊆ d'.surface := fun z hz ↦ hOd' z (hKd hz) (hKO hz)
  have hLocal : ∀ i : Fs, ∃ (ci : StripTransverseModel V)
      (e : StripW1p 0 ci.planes 4 ≃L[ℝ] Ym) (RX : W →L[ℝ] StripW1p 0 ci.planes 4)
      (LX : StripW1p 0 ci.planes 4 →L[ℝ] W) (RY : Y →L[ℝ] Ym) (LY : Ym →L[ℝ] Y),
      IsCompactOperator (e.toContinuousLinearMap.comp RX - RY.comp D) ∧
      IsCompactOperator ((D).comp LX - LY.comp e.toContinuousLinearMap) ∧
      (∀ x : W, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
        fun z ↦ (β z * ρ i z) • (x.val z).1) ∧
      ∀ y : Y, (LY (RY y) : ℂ → V) =ᵐ[S.measure] fun z ↦ (β z * ρ i z) • y z := by
    intro i
    rcases (hWin i).2.2 with ⟨P, Fr, hF, hUP, hInv⟩ | ⟨j, P, Fr, hF, hFO, hU, hInv⟩
    · obtain ⟨e, RX, LX, RY, LY, -, h1, h2, h3, h4⟩ :=
        exists_capInteriorParametrixMaps c hS hsecond P Fr hF hUP hInv hK hβ hβK (hρ i).1 (hρ i).2
      exact ⟨Fr.model, e, RX, LX, RY, LY, h1, h2, h3, h4⟩
    · obtain ⟨e, RX, LX, RY, LY, -, h1, h2, h3, h4⟩ :=
        exists_capBoundaryParametrixMaps c hS hsecond h hη hηC hη0 hηO P Fr hF hFO hU hInv hK hKd'
          hβ hβK (hρ i).1 (hρ i).2
      exact ⟨Fr.model, e, RX, LX, RY, LY, h1, h2, h3, h4⟩
  choose cj e RX LX RY LY h1 h2 h3 h4 using hLocal
  refine ⟨Fs, inferInstance, cj, e, RX, LX, RY, LY, fun i z ↦ β z * ρ i z, h1, h2, h3, h4, ?_⟩
  intro z hz
  rw [← Finset.mul_sum]
  by_cases hb : β z = 0
  · rw [hb, zero_mul]
  · rw [hSum z (hβK z hz hb), mul_one]

end Cover

end JainFirst.Unconditional.Polygon.Caps
