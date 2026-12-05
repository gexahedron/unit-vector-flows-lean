module

public import JainFirst.Analysis.RegularZeroObservationCoordinates
public import JainFirst.Analysis.LocalActionFromPhysicalShift

/-!
# Smooth local actions from actual physical observations

Finite observations give coordinates on the original regular zero set.
The continuous inverse for actual physical maps identifies the shifted
moments with actual zeros. Smoothness is then a conclusion in these
finite coordinates, and the partial action laws follow from physical
injectivity. No smooth action on the ambient Banach space is assumed.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M]
  (f : X → Y) (D : X →L[ℝ] Y) (U : Set X) (hzero : f 0 = 0)
  (physical : X → M) (Actual : M → Prop) (shift : ℝ → M → M)

/-- Inputs already constructed by the physical section, native inverse
and finite observation arguments. The only smooth shifted quantity in
the inputs is a finite-dimensional moment map, not an action. -/
structure SmoothZeroObservationData where
  zeroCoordinates : RegularZeroCoordinates f D U hzero
  read : X →L[ℝ] D.ker
  read_kernel : ∀ k : D.ker, read (k : X) = k
  physical_continuous : ContinuousOn physical U
  regional_actual : ∀ x ∈ U, f x = 0 → Actual (physical x)
  shift_continuous : Continuous (uncurry shift)
  shift_zero : ∀ m : M, shift 0 m = m
  shift_add : ∀ a b : ℝ, ∀ m : M, shift a (shift b m) = shift (a + b) m
  shift_actual : ∀ a : ℝ, ∀ m : M, Actual m → Actual (shift a m)
  inverseWindow : Set M
  inverseWindow_open : IsOpen inverseWindow
  inverseWindow_zero : physical 0 ∈ inverseWindow
  inverse : {m : M // m ∈ inverseWindow ∧ Actual m} → X
  inverse_continuous : Continuous inverse
  inverse_zero : ∀ m, m.val = physical 0 → inverse m = 0
  inverse_spec : ∀ m, inverse m ∈ U ∧ physical (inverse m) = m.val ∧ f (inverse m) = 0 ∧
    ∀ x ∈ U, physical x = m.val → f x = 0 → inverse m = x
  observationWindow : Set X
  observationWindow_open : IsOpen observationWindow
  observationWindow_zero : (0 : X) ∈ observationWindow
  observationWindow_region : observationWindow ⊆ U
  observation : M → D.ker
  observation_read : ∀ x ∈ observationWindow, observation (physical x) = read x
  moments : ℝ × X → D.ker
  moments_smooth : ContDiffOn ℝ ∞ moments (ball (0 : ℝ) 1 ×ˢ U)
  moments_physical : ∀ a : ℝ, ∀ x ∈ U, moments (a,x) = observation (shift a (physical x))

/-- A joint smooth partial translation action in coordinates of the
literal regional zero set. The local domain records both input and
output in one open base; invariance under all small shifts is not claimed. -/
structure SmoothRegionalZeroAction where
  chart : OpenPartialHomeomorph ↥{x | f x = 0} ↥D.ker
  source_region : ∀ x ∈ chart.source, (x : X) ∈ U
  zero_source : (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ chart.source
  chart_zero : chart ⟨0,hzero⟩ = 0
  inverse_zero : chart.symm 0 = ⟨0,hzero⟩
  inverse_smooth : ContDiffOn ℝ ∞ (fun k ↦ ((chart.symm k : ↥{x | f x = 0}) : X)) chart.target
  base : Set D.ker
  base_open : IsOpen base
  base_zero : (0 : D.ker) ∈ base
  base_target : base ⊆ chart.target
  radius : ℝ
  radius_pos : 0 < radius
  action : ℝ × D.ker → D.ker
  domain : Set (ℝ × D.ker)
  domain_eq : domain = (ball (0 : ℝ) radius ×ˢ base) ∩ action ⁻¹' base
  domain_open : IsOpen domain
  domain_zero : (0 : ℝ × D.ker) ∈ domain
  zero_pairs : ∀ k ∈ base, (0,k) ∈ domain
  action_zero : ∀ k ∈ base, action (0,k) = k
  action_mem : ∀ q ∈ domain, action q ∈ base
  action_smooth : ContDiffOn ℝ ∞ action domain
  physical_shift : ∀ q ∈ domain,
    physical ((chart.symm (action q) : ↥{x | f x = 0}) : X) =
      shift q.1 (physical ((chart.symm q.2 : ↥{x | f x = 0}) : X))
  inverse : ∀ q ∈ domain, (-q.1,action q) ∈ domain ∧ action (-q.1,action q) = q.2
  compose : ∀ a b : ℝ, ∀ k : D.ker,
    (b,k) ∈ domain → (a,action (b,k)) ∈ domain → (a+b,k) ∈ domain →
      action (a,action (b,k)) = action (a+b,k)
  state_smooth : ContDiffOn ℝ ∞
    (fun q ↦ ((chart.symm (action q) : ↥{x | f x = 0}) : X)) domain

variable {f D U hzero physical Actual shift}

/-- Actual native inverse and joint smooth observations construct a
joint C∞ partial action on the original regular completed zero set. -/
theorem exists_smoothRegionalZeroAction [FiniteDimensional ℝ D.ker]
    (data : SmoothZeroObservationData f D U hzero physical Actual shift) :
    Nonempty (SmoothRegionalZeroAction f D U hzero physical shift) := by
  let Z := data.zeroCoordinates
  obtain ⟨E,_,hE₀,hEZero,hERead,hESmooth⟩ :=
    exists_regularZeroObservationCoordinates Z data.read data.read_kernel
  let e := Z.chart.trans E
  let g (k : D.ker) : X := ((e.symm k : ↥{x | f x = 0}) : X)
  have hZ₀ : (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ Z.chart.source := by
    rw [Z.chart_source]
    exact Z.neighborhood_zero
  have he₀ : (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ e.source := by
    change (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ Z.chart.source ∧
      Z.chart ⟨0,hzero⟩ ∈ E.source
    refine ⟨hZ₀,?_⟩
    rw [Z.chart_origin]
    exact hE₀
  have heZero : e ⟨0,hzero⟩ = 0 := by
    change E (Z.chart ⟨0,hzero⟩) = 0
    rw [Z.chart_origin,hEZero]
  have heInvZero : e.symm 0 = ⟨0,hzero⟩ := by
    rw [← heZero]
    exact e.left_inv he₀
  have hgZero : g 0 = 0 := congrArg Subtype.val heInvZero
  have heTarget₀ : (0 : D.ker) ∈ e.target := heZero ▸ e.map_source he₀
  have heRegion (x : ↥{x | f x = 0}) (hx : x ∈ e.source) : (x : X) ∈ U := by
    change x ∈ Z.chart.source ∧ Z.chart x ∈ E.source at hx
    apply Z.neighborhood_subset
    simpa only [Z.chart_source,Set.mem_preimage] using hx.1
  have hgRegion (k : D.ker) (hk : k ∈ e.target) : g k ∈ U :=
    heRegion _ (e.map_target hk)
  have hgSmooth : ContDiffOn ℝ ∞ g e.target := by
    apply Z.inverse_smooth.comp (hESmooth.mono (show e.target ⊆ E.target from inter_subset_left))
    intro k hk
    change k ∈ E.target ∧ E.symm k ∈ Z.chart.target at hk
    exact hk.2
  have heRead (x : ↥{x | f x = 0}) (hx : x ∈ e.source) : e x = data.read (x : X) := by
    change x ∈ Z.chart.source ∧ Z.chart x ∈ E.source at hx
    change E (Z.chart x) = _
    rw [hERead,Z.chart.left_inv hx.1]
  let p (k : D.ker) := physical (g k)
  have hpContinuous : ContinuousOn p e.target :=
    data.physical_continuous.comp hgSmooth.continuousOn hgRegion
  let S := (e.target ∩ g ⁻¹' data.observationWindow) ∩
    (e.target ∩ p ⁻¹' data.inverseWindow)
  have hS : IsOpen S :=
    (hgSmooth.continuousOn.isOpen_inter_preimage e.open_target data.observationWindow_open).inter
      (hpContinuous.isOpen_inter_preimage e.open_target data.inverseWindow_open)
  have hS₀ : (0 : D.ker) ∈ S := by
    refine ⟨⟨heTarget₀,?_⟩,⟨heTarget₀,?_⟩⟩
    · change g 0 ∈ data.observationWindow
      rw [hgZero]
      exact data.observationWindow_zero
    · change physical (g 0) ∈ data.inverseWindow
      rw [hgZero]
      exact data.inverseWindow_zero
  have hSTarget : S ⊆ e.target := fun _ hk ↦ hk.1.1
  have hpInj : InjOn p S := by
    intro k hk l hl hkl
    let m : {m : M // m ∈ data.inverseWindow ∧ Actual m} :=
      ⟨p k,hk.2.2,data.regional_actual (g k) (hgRegion k hk.1.1) (e.symm k).property⟩
    have hK : data.inverse m = g k :=
      (data.inverse_spec m).2.2.2 _ (hgRegion k hk.1.1) rfl (e.symm k).property
    have hL : data.inverse m = g l :=
      (data.inverse_spec m).2.2.2 _ (hgRegion l hl.1.1) hkl.symm (e.symm l).property
    have hState : e.symm k = e.symm l := Subtype.ext (hK.symm.trans hL)
    have hCoord := congrArg e hState
    simpa only [e.right_inv hk.1.1,e.right_inv hl.1.1] using hCoord
  let B₀ : Set (ℝ × D.ker) := ball (0 : ℝ) 1 ×ˢ S
  let shifted (q : ℝ × D.ker) := shift q.1 (p q.2)
  have hP : ContinuousOn (fun q : ℝ × D.ker ↦ p q.2) B₀ :=
    hpContinuous.comp continuous_snd.continuousOn (fun _ hq ↦ hSTarget hq.2)
  have hShifted : ContinuousOn shifted B₀ :=
    data.shift_continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hP)
  let D₀ := B₀ ∩ shifted ⁻¹' data.inverseWindow
  have hB₀ : IsOpen B₀ := isOpen_ball.prod hS
  have hD₀ : IsOpen D₀ := hShifted.isOpen_inter_preimage hB₀ data.inverseWindow_open
  have hD₀Zero : (0 : ℝ × D.ker) ∈ D₀ := by
    refine ⟨⟨mem_ball_self zero_lt_one,hS₀⟩,?_⟩
    change shift 0 (physical (g 0)) ∈ data.inverseWindow
    rw [hgZero,data.shift_zero]
    exact data.inverseWindow_zero
  let toActual (q : D₀) : {m : M // m ∈ data.inverseWindow ∧ Actual m} :=
    ⟨shifted q.val,q.property.2,data.shift_actual q.val.1 (p q.val.2)
      (data.regional_actual (g q.val.2) (hgRegion _ (hSTarget q.property.1.2))
        (e.symm q.val.2).property)⟩
  have hActualContinuous : Continuous toActual :=
    (hShifted.mono inter_subset_left).domRestrict.subtype_mk
      (fun q : D₀ ↦ (toActual q).property)
  let lift (q : D₀) : ↥{x | f x = 0} :=
    ⟨data.inverse (toActual q),(data.inverse_spec (toActual q)).2.2.1⟩
  have hLift : Continuous lift :=
    (data.inverse_continuous.comp hActualContinuous).subtype_mk (fun q ↦ (lift q).property)
  let q₀ : D₀ := ⟨0,hD₀Zero⟩
  have hLiftZero : lift q₀ = ⟨0,hzero⟩ := by
    apply Subtype.ext
    apply data.inverse_zero (toActual q₀)
    change shift 0 (physical (g 0)) = physical 0
    rw [hgZero,data.shift_zero]
  let W : Set D₀ := lift ⁻¹' e.source ∩
    (fun q : D₀ ↦ ((lift q : ↥{x | f x = 0}) : X)) ⁻¹' data.observationWindow
  have hW : IsOpen W := (e.open_source.preimage hLift).inter
    (data.observationWindow_open.preimage (continuous_subtype_val.comp hLift))
  have hW₀ : q₀ ∈ W := by
    change lift q₀ ∈ e.source ∧ (lift q₀ : X) ∈ data.observationWindow
    rw [hLiftZero]
    exact ⟨he₀,data.observationWindow_zero⟩
  let D₁ : Set (ℝ × D.ker) := Subtype.val '' W
  have hD₁ : IsOpen D₁ := hD₀.isOpenMap_subtype_val W hW
  have hD₁Zero : (0 : ℝ × D.ker) ∈ D₁ := ⟨q₀,hW₀,rfl⟩
  obtain ⟨I,V,hI,hI₀,hV,hV₀,hIV⟩ := mem_nhds_prod_iff'.1 (hD₁.mem_nhds hD₁Zero)
  obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds hI₀)
  have hProduct : ball (0 : ℝ) ε ×ˢ V ⊆ D₁ :=
    fun _ hq ↦ hIV ⟨hεI hq.1,hq.2⟩
  have hD₁Sub : D₁ ⊆ B₀ := by
    rintro q ⟨w,_,rfl⟩
    exact w.property.1
  have hVS : V ⊆ S := by
    intro k hk
    have hq : ((0 : ℝ),k) ∈ ball (0 : ℝ) ε ×ˢ V := ⟨mem_ball_self hε,hk⟩
    exact (hD₁Sub (hProduct hq)).2
  let A (q : ℝ × D.ker) := data.moments (q.1,g q.2)
  have hASpec (q : ℝ × D.ker) (hq : q ∈ ball (0 : ℝ) ε ×ˢ V) :
      A q ∈ S ∧ p (A q) = shift q.1 (p q.2) := by
    obtain ⟨w,hw,heq⟩ := hProduct hq
    have hInput : q.2 ∈ e.target := hSTarget (hVS hq.2)
    have hMoment : A q = data.read (lift w : X) := by
      change data.moments (q.1,g q.2) = _
      rw [data.moments_physical q.1 (g q.2) (hgRegion _ hInput)]
      have hMap : physical (lift w : X) = shift q.1 (p q.2) := by
        have h := (data.inverse_spec (toActual w)).2.1
        change physical (lift w : X) = shifted w.val at h
        rw [heq] at h
        exact h
      rw [← hMap]
      exact data.observation_read _ hw.2
    have hCoordinate : A q = e (lift w) := hMoment.trans (heRead _ hw.1).symm
    have hTarget : A q ∈ e.target := hCoordinate.symm ▸ e.map_source hw.1
    have hState : g (A q) = (lift w : X) := by
      change ((e.symm (A q) : ↥{x | f x = 0}) : X) = _
      rw [hCoordinate,e.left_inv hw.1]
    have hMap : p (A q) = shift q.1 (p q.2) := by
      change physical (g (A q)) = _
      rw [hState]
      have h := (data.inverse_spec (toActual w)).2.1
      change physical (lift w : X) = shifted w.val at h
      rw [heq] at h
      exact h
    refine ⟨⟨⟨hTarget,?_⟩,⟨hTarget,?_⟩⟩,hMap⟩
    · change g (A q) ∈ data.observationWindow
      rw [hState]
      exact hw.2
    · change p (A q) ∈ data.inverseWindow
      rw [hMap]
      exact heq ▸ w.property.2
  have hASmooth : ContDiffOn ℝ ∞ A (ball (0 : ℝ) ε ×ˢ V) := by
    have hgParam : ContDiffOn ℝ ∞ (fun q : ℝ × D.ker ↦ g q.2)
        (ball (0 : ℝ) ε ×ˢ V) :=
      hgSmooth.comp contDiffOn_snd
        (fun (q : ℝ × D.ker) (hq : q ∈ ball (0 : ℝ) ε ×ˢ V) ↦ hSTarget (hVS hq.2))
    have hPair : ContDiffOn ℝ ∞ (fun q : ℝ × D.ker ↦ (q.1,g q.2))
        (ball (0 : ℝ) ε ×ˢ V) := contDiffOn_fst.prodMk hgParam
    apply data.moments_smooth.comp hPair
    intro q hq
    exact ⟨(hD₁Sub (hProduct hq)).1,hgRegion _ (hSTarget (hVS hq.2))⟩
  have hAZero (k : D.ker) (hk : k ∈ V) : A (0,k) = k := by
    have h := hASpec (0,k) ⟨mem_ball_self hε,hk⟩
    apply hpInj h.1 (hVS hk)
    exact h.2.trans (data.shift_zero _)
  obtain ⟨domain,hDomain,hOpen,hOrigin,hPairs,hUnit,hMem,hSmooth,hPhysical,hInverse,hCompose⟩ :=
    exists_localShiftDomain S V hV hV₀ hVS ε hε A hASmooth hAZero
      (fun q hq ↦ (hASpec q hq).1) p hpInj shift data.shift_zero data.shift_add
      (fun q hq ↦ (hASpec q hq).2)
  have hStateSmooth : ContDiffOn ℝ ∞ (fun q ↦ g (A q)) domain :=
    hgSmooth.comp hSmooth (fun q hq ↦ hSTarget (hVS (hMem q hq)))
  exact ⟨{
    chart := e
    source_region := heRegion
    zero_source := he₀
    chart_zero := heZero
    inverse_zero := heInvZero
    inverse_smooth := hgSmooth
    base := V
    base_open := hV
    base_zero := hV₀
    base_target := fun _ hk ↦ hSTarget (hVS hk)
    radius := ε
    radius_pos := hε
    action := A
    domain := domain
    domain_eq := hDomain
    domain_open := hOpen
    domain_zero := hOrigin
    zero_pairs := hPairs
    action_zero := hUnit
    action_mem := hMem
    action_smooth := hSmooth
    physical_shift := hPhysical
    inverse := hInverse
    compose := hCompose
    state_smooth := hStateSmooth }⟩

end JainFirst.Analysis
