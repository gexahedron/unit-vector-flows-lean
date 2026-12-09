module

public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
public import JainFirst.Pairwise.OrdinaryStagePreglueRawBackground
public import JainFirst.Pairwise.OrdinaryStagePreglueBackground
public import JainFirst.Pairwise.TrineHeightTailC1
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineReindexedStrips
import all JainFirst.Pairwise.TrineReindexedChords
import all JainFirst.Unconditional.PSS.NarySplitStrips
import all JainFirst.Unconditional.PSS.NarySplitChords
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip

/-!
# Actual completed backgrounds at the protected empty-stage preglue

The original finite-energy factor strips supply quantitative first-jet
profiles at each original dart. The literal base Hamiltonian flow identifies
these with the full preglue tails. A certified transport of that same core
then constructs its true bounded background and completed nonlinear section.
No nondegeneracy condition on the simultaneous product ends is used.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open TrineAmbient TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "hω₃" => SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

private theorem base_straightened_coordinate
    {input output : mixedStageChord G (P.data ∅) ∅}
    (w : Strip (P.data ∅) input output) (j : V) (i : Fin 3) (z : Point) :
    stripMap (chordFlowStraightenedMap hω w) z
        (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩) =
      toPi (stripMap (chordFlowStraightenedMap hω₃ (baseStrip G φ P j w)) z) i := by
  change chordFlow (P.data ∅) (chordParameter z.2 : ℝ) 0 (stripMap w.map z)
      (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩) =
    toPi (chordFlow (F.data aL) (chordParameter z.2 : ℝ) 0
      (stripMap (baseStrip G φ P j w).map z)) i
  have hm : stripMap (baseStrip G φ P j w).map z =
      toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j (stripMap w.map z)) := rfl
  rw [hm]
  have h := base_chordFlow_local G φ P (chordParameter z.2 : ℝ) 0 (stripMap w.map z) j
  have h' := congrArg (fun p ↦ toPi p i) h
  simpa only [toPi_toTuple, blockRestrict] using h'

private theorem exists_baseStrip_raw_tails :
    ∃ κ > (0 : ℝ),
      ∀ (input output : mixedStageChord G (P.data ∅) ∅)
        (w : Strip (P.data ∅) input output) (out : Bool) (d : Dart E),
      ∃ C > (0 : ℝ), ∀ᶠ x in (if out = true then (atBot : Filter ℝ) else atTop),
        ∀ t ∈ Width,
          DifferentiableWithinAt ℝ
            (fun z : Point ↦ ofLp (stripMap (chordFlowStraightenedMap hω w) z d : Vec3)) S (x, t) ∧
          ‖ofLp (stripMap (chordFlowStraightenedMap hω w) (x, t) d : Vec3) -
              ofLp ((if out then output else input).val chordStart d : Vec3)‖ +
            ‖fderivWithin ℝ
              (fun z : Point ↦ ofLp (stripMap (chordFlowStraightenedMap hω w) z d : Vec3)) S (x, t)‖ ≤
                C * Real.exp (-κ * |x|) := by
  classical
  obtain ⟨γ, hγ, hC1⟩ := exists_trineHeight_uniform_C1 ε P.local_pos P.local_lt_pi
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun input output w out d ↦ ?_⟩
  let e := Unconditional.PSS.vertexDartEquiv G φ
  obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective d
  let a := nativeLabelChordEquiv.symm (baseChord G φ P j input)
  let b := nativeLabelChordEquiv.symm (baseChord G φ P j output)
  let W : Strip (F.data aL) a b :=
    (nativeLabelStripHomeomorph (x := a) (y := b)).symm (baseStrip G φ P j w)
  let q := stripMap (chordFlowStraightenedMap hω₃ W)
  let c := if out then b else a
  obtain ⟨l, hl⟩ := (prescribedHeightChord_bijective (F.data aL) ε
    (F.height aL) P.local_pos P.local_lt_pi).surjective c
  have hEnd : c.val chordStart = globalArcEndPoint l.1 l.2 :=
    congrArg (fun c : HamiltonianChord (F.data aL) globalTrine globalEquators ↦ c.val chordStart) hl.symm
  obtain ⟨ψ, hp, hp₀, hTail⟩ := hC1 l out
  obtain ⟨B, hB, hTail⟩ := hTail (F.data aL) (F.height aL) (F.roundEnds aL)
    a b W hEnd κ hκ hκγ
  have hp' : c.val chordStart ∈ ψ.source := hEnd.symm ▸ hp
  have hp₀' : ψ (c.val chordStart) = 0 := by rw [hEnd]; exact hp₀
  have hρ : Tendsto (fun x : ℝ ↦ Real.exp (-κ * |x|))
      (if out = true then (atBot : Filter ℝ) else atTop) (𝓝 0) := by
    have habs : Tendsto (fun x : ℝ ↦ |x|)
        (if out = true then (atBot : Filter ℝ) else atTop) atTop := by
      cases out
      · exact tendsto_abs_atTop_atTop
      · exact tendsto_abs_atBot_atTop
    exact Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hBand : (Set.prod (univ : Set ℝ) Width) = S := by
    ext z
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hProfile : ∀ᶠ x in (if out = true then (atBot : Filter ℝ) else atTop),
      ∀ t ∈ Width, q (x, t) ∈ ψ.source ∧
        ‖ψ (q (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ q) S (x, t)‖ ≤
          B * Real.exp (-κ * |x|) := by
    have hm : (chordFlowStraightenedStrip isSymplectic_trineProductForm W).map =
        chordFlowStraightenedMap hω₃ W := rfl
    rw [hm, hBand] at hTail
    exact hTail
  obtain ⟨C, hC, hRaw⟩ := exists_closedStrip_tail_C1_smoothReadout ψ hp' hp₀'
    (fun p ↦ ofLp (toPi p i : Vec3))
    (contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := i)).comp contMDiff_toPi))
    (chordFlowStraightenedMap_smooth hω₃ W) hρ hB hProfile
  have hMap : (fun p ↦ ofLp (toPi p i : Vec3)) ∘ q =
      (fun z : Point ↦ ofLp (stripMap (chordFlowStraightenedMap hω w) z (e ⟨j, i⟩) : Vec3)) := by
    funext z
    exact congrArg (fun p : UnitSphere ↦ ofLp (p : Vec3))
      (base_straightened_coordinate G φ P w j i z).symm
  have hPoint : toPi (c.val chordStart) i =
      (if out then output else input).val chordStart (e ⟨j, i⟩) := by
    cases out <;>
      exact congrFun (toPi_toTuple _) i
  refine ⟨C, hC, ?_⟩
  filter_upwards [hRaw] with x hx t ht
  have h := hx t ht
  have hValue : ofLp (toPi (q (x, t)) i : Vec3) =
      ofLp (stripMap (chordFlowStraightenedMap hω w) (x, t) (e ⟨j, i⟩) : Vec3) :=
    congrFun hMap (x, t)
  rw [hMap] at h
  rw [hValue, hPoint] at h
  exact h

/-- Every literal empty-stage preglue has its actual completed nonlinear
coefficient section at the unchanged weight. The same full map supplies
the background and frame; only the original local strip tails are used. -/
theorem exists_basePreglueCoefficientSection {δ : ℝ} (hδ : 0 ≤ δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    {R : ℝ} {m : C(Square, Pt)} (hm : FullPhysicalPreglue G u v R m) :
    ∃ T : StripProductTransport ((hm.core G).straightened (baseAxes G φ ε)),
      Nonempty (CoefficientSection G φ (baseAxes G φ ε) (hm.core G) T (P.data ∅) δ) := by
  let a := baseAxes G φ ε
  let c := hm.core G
  let q := c.straightened a
  have hH := base_height G φ P
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified q (c.straightened_smooth a)
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
  have hEnd : ∀ positive : Bool, ∃ p : Pt,
      (∀ t, q (if positive = true then chordFinish else chordStart, t) = p) ∧
      ∀ d : Dart E, ∃ C > (0 : ℝ),
        ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Width,
          DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (x, t) ∧
          ‖ofLp (stripMap q (x, t) d : Vec3) - ofLp (p d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (x, t)‖ ≤
              C * Real.exp (-κ * |x|) := by
    intro positive
    cases positive
    · refine ⟨output.val chordStart, ?_, ?_⟩
      · intro t
        change chordFlow (mixedStageRoundData a) (t : ℝ) 0 (m (chordStart, t)) = _
        rw [← mixedStageCompatibleCore_chordFlow_eq a hH, hm.2.1,
          ← chord_eq_flow (P.data ∅) hω output t,
          chordFlow_trans (P.data ∅) hω, chordFlow_self]
      · intro d
        obtain ⟨C, hC, hTail⟩ := hTails middle output (u.longitudinalShift R) true d
        refine ⟨C, hC, ?_⟩
        filter_upwards [hTail, eventually_lt_atBot (-1 : ℝ)] with x hx hX t ht
        have he : (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) =ᶠ[𝓝[S] (x, t)]
            (fun z : Point ↦ ofLp (stripMap (chordFlowStraightenedMap hω (u.longitudinalShift R)) z d : Vec3)) := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_fst continuous_const).mem_nhds
              (show (x, t) ∈ {z : Point | z.1 < -1} from hX))] with z hz hzx
          exact congrArg (fun p : Pt ↦ ofLp (p d : Vec3))
            (preglue_straightened_left G a hH hm (z := z) hz hzx.le)
        refine ⟨(he.differentiableWithinAt_iff_of_mem ht).2 (hx t ht).1, ?_⟩
        exact (congrArg₂
          (fun (b : Fin 3 → ℝ) (L : Point →L[ℝ] (Fin 3 → ℝ)) ↦
            ‖b - ofLp (output.val chordStart d : Vec3)‖ + ‖L‖)
          (he.self_of_nhdsWithin ht) (he.fderivWithin_eq_of_mem (𝕜 := ℝ) ht)).le.trans
            (hx t ht).2
    · refine ⟨input.val chordStart, ?_, ?_⟩
      · intro t
        change chordFlow (mixedStageRoundData a) (t : ℝ) 0 (m (chordFinish, t)) = _
        rw [← mixedStageCompatibleCore_chordFlow_eq a hH, hm.2.2.1,
          ← chord_eq_flow (P.data ∅) hω input t,
          chordFlow_trans (P.data ∅) hω, chordFlow_self]
      · intro d
        obtain ⟨C, hC, hTail⟩ := hTails input middle (v.longitudinalShift (-R)) false d
        refine ⟨C, hC, ?_⟩
        filter_upwards [hTail, eventually_gt_atTop (1 : ℝ)] with x hx hX t ht
        have he : (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) =ᶠ[𝓝[S] (x, t)]
            (fun z : Point ↦ ofLp (stripMap (chordFlowStraightenedMap hω (v.longitudinalShift (-R))) z d : Vec3)) := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const continuous_fst).mem_nhds
              (show (x, t) ∈ {z : Point | 1 < z.1} from hX))] with z hz hzx
          exact congrArg (fun p : Pt ↦ ofLp (p d : Vec3))
            (preglue_straightened_right G a hH hm (z := z) hz hzx.le)
        refine ⟨(he.differentiableWithinAt_iff_of_mem ht).2 (hx t ht).1, ?_⟩
        exact (congrArg₂
          (fun (b : Fin 3 → ℝ) (L : Point →L[ℝ] (Fin 3 → ℝ)) ↦
            ‖b - ofLp (input.val chordStart d : Vec3)‖ + ‖L‖)
          (he.self_of_nhdsWithin ht) (he.fderivWithin_eq_of_mem (𝕜 := ℝ) ht)).le.trans
            (hx t ht).2
  obtain ⟨background, hCompact, hJet⟩ :=
    exists_jetBackground_of_raw_tails G a c T hCert hκ hEnd
  exact ⟨T, exists_coefficientSection_of_jetBackground G φ a c T (P.data ∅) δ
    hH hδ background hJet hCompact⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
