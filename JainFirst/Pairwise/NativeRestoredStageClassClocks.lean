module

public import JainFirst.Pairwise.OrdinaryStagePreglue
public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.StripClassConcatenation
public import JainFirst.Floer.SignedSquareReparametrization
public import JainFirst.Floer.StripEndTopology
public import JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# Original full-graph pregluing clocks

The literal chord-flow chart preglue of two actual graph-stage strips is,
after an end-fixing longitudinal reparametrization, uniformly close to their
actual sewn square. The neck estimate includes the full moving chord path;
no constant-chord assumption, class identity or convergence premise occurs.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start
  lengthShift_finish lengthShift_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {stage : Finset E}

local notation "Pt" => Dart E → UnitSphere
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Pt Fibre ∞
local notation "CI" => ChordInterval
local notation "Square" => CI × CI
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData (sphereProductForm (Dart E))}
  {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}

/-- Small displacements in the original centered chord chart give
uniform physical closeness to the entire actual chord path. -/
theorem exists_stageChordFlowChartTube_uniform_chord_displacement
    (D : StripData (sphereProductForm (Dart E)))
    (middle : HamiltonianChord D G.vertexConstraint (edgeStage stage)) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (t : ChordInterval) (x : Fibre), ‖x‖ < η →
      dist (chordFlowChartTube D ψ (t.val,x)) (middle.val t) < ε := by
  obtain ⟨r,hr,hTarget⟩ := exists_chartTubeRadius ψ hm hzero
  have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hCont : ContinuousOn (chordFlowChartTube D ψ)
      ((Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r) :=
    (chordFlowChartTube_smooth D hσ ψ).continuousOn.mono
      (fun q hq ↦ ⟨mem_univ _,hTarget hq.2⟩)
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  have hInverse : ψ.symm 0 = middle.val chordStart := by
    rw [← hzero]
    exact ψ.toPartialEquiv.left_inv hm
  have hZero (t : ChordInterval) : chordFlowChartTube D ψ (t.val,0) = middle.val t := by
    change chordFlow D 0 t.val (ψ.symm 0) = middle.val t
    rw [hInverse]
    exact chord_eq_flow D hσ middle t
  refine ⟨min r η,lt_min hr hη,?_⟩
  intro t x hx
  have hxK : (t.val,x) ∈ (Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r :=
    ⟨t.property,by simpa only [mem_closedBall,dist_zero_right] using
      (lt_of_lt_of_le hx (min_le_left _ _)).le⟩
  have hzeroK : (t.val,(0 : Fibre)) ∈
      (Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fibre) r :=
    ⟨t.property,mem_closedBall_self hr.le⟩
  rw [← hZero t]
  apply hUniform _ hxK _ hzeroK
  simpa only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg x)] using
    lt_of_lt_of_le hx (min_le_right _ _)

/-- The literal physical preglue becomes uniformly close to the matching
chord on its entire central neck, including both curved boundary traces.
No physical convergence estimate is included among the assumptions. -/
theorem eventually_stageChordFlowPreglue_neck_close
    (D : StripData (sphereProductForm (Dart E)))
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ), s ∈ Icc (-1 : ℝ) 1 → ∀ t : ChordInterval,
      dist (chordFlowChartPreglue D hω u v ψ ℓ (s,t.val)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ :=
    exists_stageChordFlowChartTube_uniform_chord_displacement D middle ψ hm hzero hε
  filter_upwards [eventually_chordFlowPreglue_coordinate_buffer D hω u v ψ hm hzero hη]
    with ℓ hBuffer
  intro s hs t
  have hz : (s,t.val) ∈ chordPreglueBuffer :=
    ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,t.property⟩
  obtain ⟨hLeft,hRight,hCoordinate⟩ := hBuffer (s,t.val) hz
  rw [chordFlowPreglue_eq_tube_of_buffer D hω u v ψ ℓ hLeft hRight]
  exact hTube t (chordFlowChartPreglueCoordinate D hω u v ψ ℓ (s,t.val))
    (mem_ball_zero_iff.1 hCoordinate)

/-- A single positive cut controls both entire original compactified
tails, including their common limiting chord. -/
theorem exists_stageGluing_compact_tail_cut
    (u : Strip D middle output) (v : Strip D input middle) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ),
      (∀ s ≥ stripParameter T, ∀ t : CI, dist (u.map (s,t)) (middle.val t) < ε) ∧
      (∀ s ≤ stripParameter (-T), ∀ t : CI, dist (v.map (s,t)) (middle.val t) < ε) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput ε hε)
  obtain ⟨b,hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput ε hε)
  let T := max 1 (max a (-b))
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hTa : a ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTb : -T ≤ b := by
    have h : -b ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  refine ⟨T,hT,?_,?_⟩
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo T).1.not_ge hs).elim
    · change dist (u.map (chordFinish,t)) (middle.val t) < ε
      rw [u.atInput,dist_self]
      exact hε
    · have hx : T ≤ x := stripParameter_strictMono.le_iff_le.mp hs
      exact (ContinuousMap.dist_apply_le_dist (f := u.slice x) (g := middle.val) t).trans_lt
        (ha x (hTa.trans hx))
  · intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (v.map (chordStart,t)) (middle.val t) < ε
      rw [v.atOutput,dist_self]
      exact hε
    · exact ((V4.stripParameter_val_mem_Ioo (-T)).2.not_ge hs).elim
    · have hx : x ≤ -T := stripParameter_strictMono.le_iff_le.mp hs
      exact (ContinuousMap.dist_apply_le_dist (f := v.slice x) (g := middle.val) t).trans_lt
        (hb x (hx.trans hTb))

/-- The literal compactified preglue admits a longitudinal clock which
fixes both ends and is uniformly close to the genuine concatenation of
the original two strips. All metric controls are derived from pregluing.
The result applies to every continuous compactification with the literal
readback and the original full exterior chord paths. -/
theorem eventually_stagePreglue_close_concatenation
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ m : C(Square,Pt),
      EqOn (stripMap m)
        (chordFlowChartPreglue D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ) Floer.closedStrip →
      (∀ t : CI, m (chordStart,t) = output.val t) →
      (∀ t : CI, m (chordFinish,t) = input.val t) →
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        dist (m.comp (squareLengthReparam q)) (u.concatenationMap v) < ε := by
  obtain ⟨T,hT,hTailL,hTailR⟩ := exists_stageGluing_compact_tail_cut u v (half_pos hε)
  filter_upwards [eventually_ge_atTop (T+1),
    eventually_stageChordFlowPreglue_neck_close D u v ψ hm hzero (half_pos hε)]
    with ℓ hℓ hCenter m hmap hOut hIn
  let a := stripParameter T
  let b := stripParameter (-T)
  let c := stripParameter 0
  let l : C(CI,CI) :=
    ⟨lengthShift (-ℓ), continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(CI,CI) :=
    ⟨lengthShift ℓ, continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  have hl₀ : l 0 = 0 := lengthShift_start _
  have hr₁ : r 1 = 1 := lengthShift_finish _
  have ha : a < 1 := (V4.stripParameter_val_mem_Ioo T).2
  have hb : 0 < b := (V4.stripParameter_val_mem_Ioo (-T)).1
  have hla : l a = stripParameter (T-ℓ) := by
    change lengthShift (-ℓ) (stripParameter T) = _
    simp only [lengthShift_stripParameter,sub_eq_add_neg]
  have hrb : r b = stripParameter (-T+ℓ) := lengthShift_stripParameter _ _
  have hlc : l a ≤ c := by
    rw [hla]
    exact stripParameter_strictMono.monotone (by linarith)
  have hcr : c ≤ r b := by
    rw [hrb]
    exact stripParameter_strictMono.monotone (by linarith)
  have hRead (s : ℝ) (t : CI) : m (stripParameter s,t) =
      chordFlowChartPreglue D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ (s,t.val) := by
    simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using
      hmap (show (s,t.val) ∈ Floer.closedStrip from t.property)
  have hLeft (s : ℝ) (hs : s ≤ -1) (t : CI) :
      m (stripParameter s,t) = u.map (stripParameter (s+ℓ),t) := by
    rw [hRead, chordFlowChartPreglue_left D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ
      (z := (s,t.val)) t.property hs]
    simp only [stripMap,Prod.mk_add_mk,add_zero,projIcc_of_mem zero_le_one t.property]
  have hRight (s : ℝ) (hs : 1 ≤ s) (t : CI) :
      m (stripParameter s,t) = v.map (stripParameter (s-ℓ),t) := by
    rw [hRead, chordFlowChartPreglue_right D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ
      (z := (s,t.val)) t.property hs]
    simp only [stripMap,Prod.mk_sub_mk,sub_zero,projIcc_of_mem zero_le_one t.property]
  have hLeftComparison : ∀ s ≤ a, ∀ t,
      dist (m (l s,t)) (u.compactifiedPath s t) < ε := by
    intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (m (lengthShift (-ℓ) chordStart,t)) (u.map (chordStart,t)) < ε
      rw [lengthShift_start,hOut,u.atOutput,dist_self]
      exact hε
    · exact (ha.not_ge hs).elim
    · have hx : x ≤ T := stripParameter_strictMono.le_iff_le.mp hs
      change dist (m (lengthShift (-ℓ) (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hs' : x + -ℓ ≤ -1 := by linarith
      rw [hLeft _ hs',neg_add_cancel_right,dist_self]
      exact hε
  have hRightComparison : ∀ s ≥ b, ∀ t,
      dist (m (r s,t)) (v.compactifiedPath s t) < ε := by
    intro s hs t
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact (hb.not_ge hs).elim
    · change dist (m (lengthShift ℓ chordFinish,t)) (v.map (chordFinish,t)) < ε
      rw [lengthShift_finish,hIn,v.atInput,dist_self]
      exact hε
    · have hx : -T ≤ x := stripParameter_strictMono.le_iff_le.mp hs
      change dist (m (lengthShift ℓ (stripParameter x),t)) (v.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hs' : 1 ≤ x+ℓ := by linarith
      rw [hRight _ hs',add_sub_cancel_right,dist_self]
      exact hε
  have hNeck : ∀ s ∈ Icc (l a) (r b), ∀ t : CI,
      dist (m (s,t)) (middle.val t) < ε/2 := by
    intro s hs t
    rw [hla,hrb] at hs
    rcases param_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((V4.stripParameter_val_mem_Ioo (T-ℓ)).1.not_ge hs.1).elim
    · exact ((V4.stripParameter_val_mem_Ioo (-T+ℓ)).2.not_ge hs.2).elim
    · have hx₀ : T-ℓ ≤ x := stripParameter_strictMono.le_iff_le.mp hs.1
      have hx₁ : x ≤ -T+ℓ := stripParameter_strictMono.le_iff_le.mp hs.2
      by_cases hL : x ≤ -1
      · rw [hLeft x hL]
        exact hTailL _ (stripParameter_strictMono.monotone (by linarith)) t
      by_cases hR : 1 ≤ x
      · rw [hRight x hR]
        exact hTailR _ (stripParameter_strictMono.monotone (by linarith)) t
      rw [hRead]
      exact hCenter x ⟨(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩ t
  obtain ⟨q,hq₀,hq₁,hClose⟩ := exists_squareLengthReparam_close_of_two_level_controls
    m u.compactifiedPath v.compactifiedPath l r hl₀ hr₁ ha hb hlc hcr hε
    hLeftComparison hRightComparison hNeck hTailL hTailR
  exact ⟨q,hq₀,hq₁,hClose⟩

end JainFirst.Pairwise.NativeRestoredStage
