module

public import JainFirst.Pairwise.NativeBaseStagePreglueError
public import JainFirst.Pairwise.NativeRestoredStageClassClocks
public import JainFirst.Pairwise.TrineSpatialGluingNeckControl
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# A common compactified clock for the literal base-stage preglue

Each retained vertex chart gives uniform physical convergence on the neck
to the same full middle-chord path. Finitely many vertex factors give the
corresponding estimate on every original dart. One longitudinal clock for
the entire graph then compares the full assembled square to the actual
concatenation; the clocks are not selected separately for the vertices.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue TrineReindex
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start
  lengthShift_finish lengthShift_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "Pt" => Dart E → UnitSphere
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {input middle output : mixedStageChord G (P.data ∅) ∅}

/-- The entire original base preglue converges to the full matching chord
on its closed neck. The threshold precedes every choice of compactified
base packet and works simultaneously for every original dart. -/
theorem eventually_basePreglue_neck_close
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ B : BasePregluePacket G φ P u v R,
      ∀ (s : ℝ), s ∈ Icc (-1 : ℝ) 1 → ∀ t : CI,
        dist (B.map (stripParameter s,t)) (middle.val t) < ε := by
  have hLocal (j : V) : ∀ᶠ R : ℝ in atTop, ∀ (s : ℝ),
      s ∈ Icc (-1 : ℝ) 1 → ∀ t : CI,
        dist (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
          (baseStrip G φ P j u) (baseStrip G φ P j v)
          (baseChart G φ P middle j).chart R (s,t.val))
          ((baseChord G φ P j middle).val t) < ε / 2 := by
    let ci := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j input)
    let cm := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j middle)
    let co := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j output)
    let ul : Strip (F.data aL) cm co :=
      (TrineAmbient.nativeLabelStripHomeomorph (x := cm) (y := co)).symm
        (baseStrip G φ P j u)
    let vl : Strip (F.data aL) ci cm :=
      (TrineAmbient.nativeLabelStripHomeomorph (x := ci) (y := cm)).symm
        (baseStrip G φ P j v)
    exact TrineAmbient.eventually_trineChordFlowPreglue_neck_close (F.data aL)
      ul vl
      (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
      (baseChart G φ P middle j).center_zero (half_pos hε)
  filter_upwards [eventually_all.2 hLocal] with R hR B s hs t
  apply lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).2 ?_) (half_lt_self hε)
  intro d
  obtain ⟨⟨j,k⟩,rfl⟩ := (JainFirst.Unconditional.PSS.vertexDartEquiv G φ).surjective d
  have hFormula := B.map_formula G φ P
    (show (s,t.val) ∈ Floer.closedStrip from t.property)
  have hMap : B.map (stripParameter s,t) = basePreglueFormula G φ P u v R (s,t.val) := by
    simpa only [stripMap, projIcc_of_mem zero_le_one t.property] using hFormula
  rw [hMap]
  rw [basePreglueFormula, JainFirst.Unconditional.PSS.blockAssemble_apply]
  change dist (toPi (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
    (baseStrip G φ P j u) (baseStrip G φ P j v)
    (baseChart G φ P middle j).chart R (s,t.val)) k)
    (middle.val t (JainFirst.Unconditional.PSS.vertexDartEquiv G φ ⟨j,k⟩)) ≤ ε / 2
  have hMiddle : toPi ((baseChord G φ P j middle).val t) k =
      middle.val t (JainFirst.Unconditional.PSS.vertexDartEquiv G φ ⟨j,k⟩) := by
    change toPi (toTuple (JainFirst.Unconditional.PSS.blockRestrict
      (JainFirst.Unconditional.PSS.vertexDartEquiv G φ) j (middle.val t))) k = _
    rw [toPi_toTuple]
    rfl
  rw [← hMiddle]
  exact (JainFirst.Unconditional.StageGluing.Frames.BaseNeck.dist_toPi_le _ _ k).trans
    (hR j s hs t).le

/-- A single end-fixing longitudinal clock makes the original whole base
preglue uniformly close to the actual sewn full-dart square. Every neck
and tail estimate is derived from the actual two component strips. -/
theorem eventually_basePreglue_close_concatenation
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ B : BasePregluePacket G φ P u v ℓ,
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        dist (B.map.comp (squareLengthReparam q)) (u.concatenationMap v) < ε := by
  obtain ⟨T,hT,hTailL,hTailR⟩ := exists_stageGluing_compact_tail_cut u v (half_pos hε)
  filter_upwards [eventually_ge_atTop (T+1),
    eventually_basePreglue_neck_close G φ P u v (half_pos hε)]
    with ℓ hℓ hCenter B
  let m := B.map
  have hOut := B.physical.2.1
  have hIn := B.physical.2.2.1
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
  have hLeft (s : ℝ) (hs : s ≤ -1) (t : CI) :
      m (stripParameter s,t) = u.map (stripParameter (s+ℓ),t) := by
    have h := B.physical.2.2.2.2.2.1 (s,t.val) t.property hs
    simpa only [stripMap,Prod.mk_add_mk,add_zero,projIcc_of_mem zero_le_one t.property]
      using h
  have hRight (s : ℝ) (hs : 1 ≤ s) (t : CI) :
      m (stripParameter s,t) = v.map (stripParameter (s-ℓ),t) := by
    have h := B.physical.2.2.2.2.2.2.1 (s,t.val) t.property hs
    simpa only [stripMap,Prod.mk_sub_mk,sub_zero,projIcc_of_mem zero_le_one t.property]
      using h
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
      exact hCenter B x ⟨(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩ t
  obtain ⟨q,hq₀,hq₁,hClose⟩ := exists_squareLengthReparam_close_of_two_level_controls
    m u.compactifiedPath v.compactifiedPath l r hl₀ hr₁ ha hb hlc hcr hε
    hLeftComparison hRightComparison hNeck hTailL hTailR
  exact ⟨q,hq₀,hq₁,hClose⟩

end JainFirst.Pairwise.NativeRestoredStage
