module

public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.StripGluingSmooth
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import JainFirst.StripEndConvergence

/-! Physical pregluing uses the ordinary simultaneous boundary chart
after straightening by the actual Hamiltonian flow. The compactified
trial map retains the native ends and both curved trace conditions. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] {form : SmoothTwoForm I M} (A : StripData form) (hω : form.IsSymplectic)
  {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
  (u : Strip A middle output) (v : Strip A input middle)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)

local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Space" => 𝓘(ℝ, Point)
local notation "UL" => stripMap (chordFlowStraightenedMap hω.isNondegenerate u)
local notation "VR" => stripMap (chordFlowStraightenedMap hω.isNondegenerate v)

/-- Splice the two reverse-flow maps in one common chart. The original
reverse-flow maps are used exactly outside the cutoff window. -/
@[expose] def chordFlowChartPreglueStraight (R : ℝ) : Point → M :=
  StripGluing.chartPreglue ψ.toOpenPartialHomeomorph UL VR R

local notation "WF" => chordFlowChartPreglueStraight A hω u v ψ

/-- The actual physical map after flowing the spliced value forward
by its transverse time in the original pair Hamiltonian. -/
@[expose] def chordFlowChartPreglue (R : ℝ) (z : Point) : M :=
  chordFlow A 0 z.2 (WF R z)

local notation "WP" => chordFlowChartPreglue A hω u v ψ

omit [I.Boundaryless] in
theorem chordFlowChartPreglue_left (R : ℝ) {z : Point}
    (hz : z ∈ closedStrip) (hs : z.1 ≤ -1) :
    WP R z = stripMap u.map (z + (R,0)) := by
  have ht : (z + (R,0)).2 = z.2 := add_zero _
  have hS : z + (R,0) ∈ closedStrip := by
    change (z + (R,0)).2 ∈ Width
    rw [ht]
    exact hz
  change chordFlow A 0 z.2 (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph UL VR R z) = _
  rw [StripGluing.chartPreglue_left _ _ _ hs,
    stripMap_chordFlowStraightenedMap hω.isNondegenerate u hS,
    ht, chordFlow_trans A hω.isNondegenerate, chordFlow_self]

omit [I.Boundaryless] in
theorem chordFlowChartPreglue_right (R : ℝ) {z : Point}
    (hz : z ∈ closedStrip) (hs : 1 ≤ z.1) :
    WP R z = stripMap v.map (z - (R,0)) := by
  have ht : (z - (R,0)).2 = z.2 := sub_zero _
  have hS : z - (R,0) ∈ closedStrip := by
    change (z - (R,0)).2 ∈ Width
    rw [ht]
    exact hz
  change chordFlow A 0 z.2 (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph UL VR R z) = _
  rw [StripGluing.chartPreglue_right _ _ _ hs,
    stripMap_chordFlowStraightenedMap hω.isNondegenerate v hS,
    ht, chordFlow_trans A hω.isNondegenerate, chordFlow_self]

omit [I.Boundaryless] in
private theorem straightened_lower {i o : HamiltonianChord A L₀ L₁} (w : Strip A i o) (s : ℝ) :
    stripMap (chordFlowStraightenedMap hω.isNondegenerate w) (s,0) ∈ L₀ := by
  have h₀ : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩
  simpa only [stripMap,h₀] using
    chordFlowStraightenedMap_atLower hω.isNondegenerate w (stripParameter s)

omit [I.Boundaryless] in
private theorem straightened_upper {i o : HamiltonianChord A L₀ L₁} (w : Strip A i o) (s : ℝ) :
    stripMap (chordFlowStraightenedMap hω.isNondegenerate w) (s,1) ∈ chordFlow A 0 1 ⁻¹' L₁ := by
  have h₁ : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one ⟨zero_le_one,le_rfl⟩
  simpa only [stripMap,h₁] using
    chordFlowStraightenedMap_atUpper hω.isNondegenerate w (stripParameter s)

private theorem straightened_preglue_tendsto_atBot (R : ℝ) :
    TendstoUniformlyOn (fun s t ↦ WF R (s,t)) (fun _ ↦ output.val chordStart) atBot Width := by
  have hU : TendstoUniformlyOn (fun s t ↦ UL (s,t)) (fun _ ↦ output.val chordStart) atBot Width :=
    (tendsto_prod_principal_iff (F := fun s t : ℝ ↦ UL (s,t))).1
      (chordFlowStraightened_tendsto_end hω u true)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨s₀,hs₀⟩ := eventually_atBot.mp (Metric.tendstoUniformlyOn_iff.mp hU ε hε)
  filter_upwards [eventually_le_atBot (min (-1) (s₀-R))] with s hs t ht
  have hs' := hs.trans (min_le_left (-1) (s₀-R))
  have hu : s+R ≤ s₀ := by have := hs.trans (min_le_right (-1) (s₀-R)); linarith
  change dist (output.val chordStart) (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph UL VR R (s,t)) < ε
  rw [StripGluing.chartPreglue_left _ _ _ hs',Prod.mk_add_mk,add_zero]
  exact hs₀ (s+R) hu t ht

private theorem straightened_preglue_tendsto_atTop (R : ℝ) :
    TendstoUniformlyOn (fun s t ↦ WF R (s,t)) (fun _ ↦ input.val chordStart) atTop Width := by
  have hV : TendstoUniformlyOn (fun s t ↦ VR (s,t)) (fun _ ↦ input.val chordStart) atTop Width :=
    (tendsto_prod_principal_iff (F := fun s t : ℝ ↦ VR (s,t))).1
      (chordFlowStraightened_tendsto_end hω v false)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hV ε hε)
  filter_upwards [eventually_ge_atTop (max 1 (s₀+R))] with s hs t ht
  have hs' := (le_max_left 1 (s₀+R)).trans hs
  have hv : s₀ ≤ s-R := by have := (le_max_right 1 (s₀+R)).trans hs; linarith
  change dist (input.val chordStart) (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph UL VR R (s,t)) < ε
  rw [StripGluing.chartPreglue_right _ _ _ hs',Prod.mk_sub_mk,sub_zero]
  exact hs₀ (s-R) hv t ht

set_option maxHeartbeats 3400000 in
/-- The physical pregluing extends to the actual native square, with
the original external chord maps and both nonlinear boundary traces. -/
theorem eventually_chordFlowChartPreglue_compactified
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ W)
    (hflat₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hflat₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' L₁) Q₁) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Sq,M),
      EqOn (stripMap m) (WP R) closedStrip ∧
      ContMDiffOn Space I ∞ (stripMap m) closedStrip ∧
      (∀ t : ChordInterval, m (chordStart,t) = output.val t) ∧
      (∀ t : ChordInterval, m (chordFinish,t) = input.val t) ∧
      (∀ s : ChordInterval, m (s,chordStart) ∈ L₀) ∧
      (∀ s : ChordInterval, m (s,chordFinish) ∈ L₁) := by
  have hUL := chordFlowStraightened_tendsto_end hω u false
  have hVR := chordFlowStraightened_tendsto_end hω v true
  have hBand : (univ : Set ℝ) ×ˢ Width ⊆ closedStrip := fun _ hz ↦ hz.2
  have huS := (chordFlowStraightenedMap_smooth hω.isNondegenerate u).mono hBand
  have hvS := (chordFlowStraightenedMap_smooth hω.isNondegenerate v).mono hBand
  filter_upwards [StripGluing.eventually_contMDiffOn_chartPreglue ψ hm hzero huS hvS hUL hVR,
    StripGluing.eventually_chartPreglue_boundary ψ.toOpenPartialHomeomorph hm hzero hUL hVR
      L₀ (chordFlow A 0 1 ⁻¹' L₁) Q₀ Q₁ hflat₀ hflat₁
      (straightened_lower A hω u) (straightened_upper A hω u)
      (straightened_lower A hω v) (straightened_upper A hω v)] with R hR hB
  obtain ⟨F,hF,hMinus,hPlus⟩ := exists_continuous_stripCompactification hR.continuousOn
    (straightened_preglue_tendsto_atBot A hω u v ψ R) (straightened_preglue_tendsto_atTop A hω u v ψ R)
  let q (a : Sq) : M := F (stripEndHomeomorph.symm a.1,a.2)
  have hq : Continuous q := F.continuous.comp
    ((stripEndHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  let m : C(Sq,M) :=
    ⟨fun a ↦ chordFlow A 0 a.2.val (q a),
      (chordFlow_contMDiff A hω.isNondegenerate).continuous.comp
        ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk hq)⟩
  have hFinite (s : ℝ) : stripEndHomeomorph.symm (stripParameter s) = (s : EReal) :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have hBot : stripEndHomeomorph.symm chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have hTop : stripEndHomeomorph.symm chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  have hRead (s : ℝ) (t : ChordInterval) : m (stripParameter s,t) = WP R (s,t.val) := by
    change chordFlow A 0 t.val (F (stripEndHomeomorph.symm (stripParameter s),t)) =
      chordFlow A 0 t.val (WF R (s,t.val))
    simp only [hFinite,hF,chordFlowChartPreglueStraight]
  have hEq : EqOn (stripMap m) (WP R) closedStrip := by
    intro z hz
    simpa only [stripMap,projIcc_of_mem zero_le_one hz] using hRead z.1 (⟨z.2,hz⟩ : ChordInterval)
  have hFwd : ContMDiffOn Space I ∞ (WP R) closedStrip := by
    have ht : ContMDiff Space 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) := contDiff_snd.contMDiff
    have hs : ContMDiffOn Space I ∞ (WF R) closedStrip := hR.mono fun _ hz ↦ ⟨mem_univ _,hz⟩
    exact (chordFlow_contMDiff A hω.isNondegenerate).comp_contMDiffOn
      (((contMDiff_const (c := (0 : ℝ))).prodMk ht).contMDiffOn.prodMk hs)
  have hM (t : ChordInterval) : m (chordStart,t) = output.val t := by
    change chordFlow A 0 t.val (F (stripEndHomeomorph.symm chordStart,t)) = _
    rw [hBot,hMinus]
    exact chord_eq_flow A hω.isNondegenerate output t
  have hP (t : ChordInterval) : m (chordFinish,t) = input.val t := by
    change chordFlow A 0 t.val (F (stripEndHomeomorph.symm chordFinish,t)) = _
    rw [hTop,hPlus]
    exact chord_eq_flow A hω.isNondegenerate input t
  have hTrace (s : ℝ) : WP R (s,0) ∈ L₀ ∧ WP R (s,1) ∈ L₁ := by
    constructor
    · change chordFlow A 0 0 (WF R (s,0)) ∈ L₀
      rw [chordFlow_self]
      exact hB.1 s
    · exact hB.2 s
  refine ⟨m,hEq,hFwd.congr hEq,hM,hP,?_,?_⟩
  · intro s
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => rw [stripEndHomeomorph_bot,hM]; exact output.property.1
    | top => rw [stripEndHomeomorph_top,hP]; exact input.property.1
    | coe s => rw [stripEndHomeomorph_coe,hRead]; exact (hTrace s).1
  · intro s
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => rw [stripEndHomeomorph_bot,hM]; exact output.property.2.1
    | top => rw [stripEndHomeomorph_top,hP]; exact input.property.2.1
    | coe s => rw [stripEndHomeomorph_coe,hRead]; exact (hTrace s).2

omit [I.Boundaryless] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
private theorem stripResidual_eq_of_strip_germ (m n : C(Sq,M)) {z : Point}
    (he : stripMap m =ᶠ[𝓝 z] stripMap n) :
    (stripResidual A m z : E) = (stripResidual A n z : E) := by
  let d (b : C(Sq,M)) : Point →L[ℝ] E := mfderiv Space I (stripMap b) z
  let J (x : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2,x)
  let X (x : M) : E := form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2,y)) x
  have hD : d m = d n := by
    unfold d
    rw [he.mfderiv_eq (I := Space) (I' := I)]
    rfl
  change d m (1,0) + J (stripMap m z) (d m (0,1) - X (stripMap m z)) =
    d n (1,0) + J (stripMap n z) (d n (0,1) - X (stripMap n z))
  rw [hD,he.eq_of_nhds]

omit [I.Boundaryless] in
set_option maxHeartbeats 2300000 in
/-- Off the fixed cutoff window the actual native residual vanishes,
since the physical germ is exactly an original translated solution. -/
theorem chordFlowChartPreglue_residual_zero_off_neck (R : ℝ) (m : C(Sq,M))
    (hmap : EqOn (stripMap m) (WP R) closedStrip) {z : Point} (hz : z ∈ openStrip)
    (hs : 1 < |z.1|) : stripResidual A m z = 0 := by
  have hStrip : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hSides : z.1 < -1 ∨ 1 < z.1 := by
    rcases lt_abs.mp hs with hR | hL
    · exact Or.inr hR
    · exact Or.inl (by linarith)
  rcases hSides with hL | hR
  · let mL := (u.longitudinalShift R).map
    have he : stripMap m =ᶠ[𝓝 z] stripMap mL := by
      filter_upwards [hStrip,continuous_fst.continuousAt.eventually_lt continuousAt_const hL] with x hx hxL
      rw [hmap (Ioo_subset_Icc_self hx),chordFlowChartPreglue_left A hω u v ψ R (Ioo_subset_Icc_self hx) hxL.le]
      simp only [mL,Strip.longitudinalShift_map,stripMap_compactStripShift]
      exact congrArg (stripMap u.map) (Prod.ext rfl (add_zero _))
    exact (stripResidual_eq_of_strip_germ A m mL he).trans ((u.longitudinalShift R).equation z hz)
  · let mR := (v.longitudinalShift (-R)).map
    have he : stripMap m =ᶠ[𝓝 z] stripMap mR := by
      filter_upwards [hStrip,continuousAt_const.eventually_lt continuous_fst.continuousAt hR] with x hx hxR
      rw [hmap (Ioo_subset_Icc_self hx),chordFlowChartPreglue_right A hω u v ψ R (Ioo_subset_Icc_self hx) hxR.le]
      simp only [mR,Strip.longitudinalShift_map,stripMap_compactStripShift]
      exact congrArg (stripMap v.map) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
    exact (stripResidual_eq_of_strip_germ A m mR he).trans ((v.longitudinalShift (-R)).equation z hz)

end JainFirst.Floer.V4
