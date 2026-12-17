module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.Instance
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# The spliced product transport and its uniform jet bound

`splicedTransport`: for a `FullPhysicalPreglue` (any stage) whose splice is well defined at every
dart, the product of the spliced sphere transports. `exists_splicedTransport_jet_bound`: its true
jet is bounded by a constant depending only on the fixed data, the jet bounds of the two fixed
transports, and the bound `Λ₁` of the raw straightened preglue derivative on the window `|s| ≤ 1`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "S₀" => Floer.closedStrip
local notation "Q" => ChordInterval × ChordInterval

theorem norm_fderivWithin_apply_le {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {f : ℝ × ℝ → ∀ i, X i}
    {z : ℝ × ℝ} (hf : DifferentiableWithinAt ℝ f S₀ z) (hz : z ∈ S₀) (i : ι) :
    ‖fderivWithin ℝ (fun w ↦ f w i) S₀ z‖ ≤ ‖fderivWithin ℝ f S₀ z‖ := by
  have h : HasFDerivWithinAt (fun w ↦ f w i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := X) i).comp (fderivWithin ℝ f S₀ z)) S₀ z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := X) i).hasFDerivAt.comp_hasFDerivWithinAt z
      hf.hasFDerivWithinAt
  rw [h.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  exact (norm_le_pi_norm _ i).trans (ContinuousLinearMap.le_opNorm _ w)

theorem norm_fderivWithin_pi_le {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {f : ℝ × ℝ → ∀ i, X i}
    {z : ℝ × ℝ} (hf : ∀ i, DifferentiableWithinAt ℝ (fun w ↦ f w i) S₀ z) (hz : z ∈ S₀)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖fderivWithin ℝ (fun w ↦ f w i) S₀ z‖ ≤ C) :
    ‖fderivWithin ℝ f S₀ z‖ ≤ C := by
  rw [fderivWithin_pi hf (uniqueDiffOn_closedStrip' z hz)]
  exact ContinuousLinearMap.norm_pi_le_of_le hb hC

section Family

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
  {input middle output : mixedStageChord G A s}
  {u : Strip A middle output} {v : Strip A input middle} {a : Dart E → Vec3}
  (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
  (Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
  (Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a))

/-- The splice is well defined at every dart. -/
def AllGood {R : ℝ} {m : C(Q, Dart E → UnitSphere)} (hm : FullPhysicalPreglue G u v R m) : Prop :=
  ∀ d : Dart E, (spliceDataAt G a hm d).Good (Tu.coords d) (Tv.coords d)
    (middle.val chordStart d) (orthoVec (middle.val chordStart d))

/-- **The spliced product transport of the straightened literal preglue.** -/
def splicedTransport {R : ℝ} {m : C(Q, Dart E → UnitSphere)} (hm : FullPhysicalPreglue G u v R m)
    (hG : AllGood Tu Tv hm) :
    StripProductTransport ((FullPhysicalPreglue.core G hm).straightened a) :=
  ⟨fun d ↦ (spliceDataAt G a hm d).transport (spliceFixedAt G u v a hH Tu Tv d) (hG d)⟩

theorem splicedTransport_matrix {R : ℝ} {m : C(Q, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) (hG : AllGood Tu Tv hm) (d : Dart E) (q : Q) :
    ((splicedTransport hH Tu Tv hm hG).coords d).matrix q =
      (spliceDataAt G a hm d).matrixFun (Tu.coords d) (Tv.coords d) (middle.val chordStart d)
        (orthoVec (middle.val chordStart d)) q := rfl

variable {Tu Tv}

/-- The raw straightened preglue has bounded derivative on the whole closed strip: `Λ₁` on the
window, the fixed strips' jets outside. -/
theorem norm_fderivWithin_rawMap_le {R : ℝ} {m : C(Q, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) {Λu Λv Λ₁ : ℝ}
    (hTu : StripFrameJetBound G u a Tu Λu) (hTv : StripFrameJetBound G v a Tv Λv)
    (h₁ : ∀ z ∈ S₀, |z.1| ≤ 1 →
      ‖fderivWithin ℝ (rawMap G a (FullPhysicalPreglue.core G hm)) S₀ z‖ ≤ Λ₁)
    {z : ℝ × ℝ} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (rawMap G a (FullPhysicalPreglue.core G hm)) S₀ z‖ ≤
      max Λ₁ (max (2 * Λu) (2 * Λv)) := by
  by_cases hw : |z.1| ≤ 1
  · exact (h₁ z hz hw).trans (le_max_left _ _)
  rcases lt_or_ge z.1 0 with hneg | hpos
  · have hlt' : z.1 < -1 := by
      by_contra h
      exact hw (abs_le.2 ⟨by linarith, by linarith⟩)
    have hev : rawMap G a (FullPhysicalPreglue.core G hm) =ᶠ[𝓝[S₀] z]
        fun w ↦ rawMap G a (MixedStageCompatibleCoreMap.ofStrip G u) (w.1 + R, w.2) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show z ∈ {w : ℝ × ℝ | w.1 < -1} from hlt'))] with w hw'
      funext d
      have hq : ((stripParameter w.1 : ChordInterval) : ℝ) ≤ stripParameter (-1) :=
        stripParameter_val_le.2 (le_of_lt hw')
      have h := congrFun (preglue_column_left G a hm (q := (stripParameter w.1, chordParameter w.2))
        hq) d
      simp only [rawMap, stripMap]
      rw [h, lengthShift_stripParameter]
    have hz' : (z.1 + R, z.2) ∈ S₀ := hz
    have hd := (contDiffOn_rawMap G a (MixedStageCompatibleCoreMap.ofStrip G u)).differentiableOn
      (by simp) _ hz'
    rw [hev.fderivWithin_eq_of_mem hz,
      (hasFDerivWithinAt_translate R hd).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    exact (norm_fderivWithin_raw_le_jet G a _ Tu hz').trans
      ((mul_le_mul_of_nonneg_left (hTu _ hz') (by norm_num)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  · have hgt : 1 < z.1 := by
      by_contra h
      exact hw (abs_le.2 ⟨by linarith, by linarith⟩)
    have hev : rawMap G a (FullPhysicalPreglue.core G hm) =ᶠ[𝓝[S₀] z]
        fun w ↦ rawMap G a (MixedStageCompatibleCoreMap.ofStrip G v) (w.1 + -R, w.2) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show z ∈ {w : ℝ × ℝ | 1 < w.1} from hgt))] with w hw'
      funext d
      have hq : (stripParameter 1 : ℝ) ≤ ((stripParameter w.1 : ChordInterval) : ℝ) :=
        stripParameter_val_le.2 (le_of_lt hw')
      have h := congrFun (preglue_column_right G a hm (q := (stripParameter w.1, chordParameter w.2))
        hq) d
      simp only [rawMap, stripMap]
      rw [h, lengthShift_stripParameter]
    have hz' : (z.1 + -R, z.2) ∈ S₀ := hz
    have hd := (contDiffOn_rawMap G a (MixedStageCompatibleCoreMap.ofStrip G v)).differentiableOn
      (by simp) _ hz'
    rw [hev.fderivWithin_eq_of_mem hz,
      (hasFDerivWithinAt_translate (-R) hd).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    exact (norm_fderivWithin_raw_le_jet G a _ Tv hz').trans
      ((mul_le_mul_of_nonneg_left (hTv _ hz') (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

theorem norm_fderivWithin_fixed_matrix_le {i o : mixedStageChord G A s} {w : Strip A i o}
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
    {Λ : ℝ} (hT : StripFrameJetBound G w a T Λ) (d : Dart E) {z : ℝ × ℝ} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (stripMap (T.coords d).matrix) S₀ z‖ ≤ 2 * Λ := by
  have hd : DifferentiableWithinAt ℝ (stripMap T.matrixMap) S₀ z :=
    (T.matrixMap_smooth.differentiableOn (by simp)) z hz
  have h := norm_fderivWithin_apply_le hd hz d
  exact h.trans ((norm_fderivWithin_matrix_le_jet G a _ T hz).trans
    (mul_le_mul_of_nonneg_left (hT z hz) (by norm_num)))

variable (Tu Tv) in
/-- **Uniform jet bound of the spliced product transport.** -/
theorem exists_splicedTransport_jet_bound {Λu Λv : ℝ} (hTu : StripFrameJetBound G u a Tu Λu)
    (hTv : StripFrameJetBound G v a Tv Λv) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (m : C(Q, Dart E → UnitSphere))
      (hm : FullPhysicalPreglue G u v R m) (hG : AllGood Tu Tv hm) (Λ₁ : ℝ),
      (∀ z ∈ S₀, |z.1| ≤ 1 →
        ‖fderivWithin ℝ (rawMap G a (FullPhysicalPreglue.core G hm)) S₀ z‖ ≤ Λ₁) →
      ∀ z ∈ S₀, ‖mixedStageCompatibleCoreSpatialJetAt G a (FullPhysicalPreglue.core G hm)
          (splicedTransport hH Tu Tv hm hG) z‖ ≤
        3 + max Λ₁ (max (2 * Λu) (2 * Λv)) +
          C * (max Λ₁ (max (2 * Λu) (2 * Λv)) + 2 * Λu + 2 * Λv + 1) := by
  have hΛu : 0 ≤ Λu := (norm_nonneg _).trans (hTu ((0 : ℝ), (0 : ℝ)) ⟨le_rfl, zero_le_one⟩)
  have hΛv : 0 ≤ Λv := (norm_nonneg _).trans (hTv ((0 : ℝ), (0 : ℝ)) ⟨le_rfl, zero_le_one⟩)
  choose Cd hCd0 hCd using fun d : Dart E ↦
    exists_matrixFun_fderiv_bound (spliceFixedAt G u v a hH Tu Tv d)
  refine ⟨∑ d, Cd d, Finset.sum_nonneg fun d _ ↦ hCd0 d, fun R m hm hG Λ₁ h₁ z hz ↦ ?_⟩
  have hA := norm_fderivWithin_rawMap_le hm hTu hTv h₁ hz
  have hm1 := le_max_right Λ₁ (max (2 * Λu) (2 * Λv))
  have hm2 := le_max_left (2 * Λu) (2 * Λv)
  have hAnn : 0 ≤ max Λ₁ (max (2 * Λu) (2 * Λv)) + 2 * Λu + 2 * Λv + 1 := by linarith
  have hJ : ‖fderivWithin ℝ (stripMap (splicedTransport hH Tu Tv hm hG).matrixMap) S₀ z‖ ≤
      (∑ d, Cd d) * (max Λ₁ (max (2 * Λu) (2 * Λv)) + 2 * Λu + 2 * Λv + 1) := by
    refine norm_fderivWithin_pi_le (fun d ↦ ?_) hz
      (mul_nonneg (Finset.sum_nonneg fun d _ ↦ hCd0 d) hAnn) (fun d ↦ ?_)
    · exact (((splicedTransport hH Tu Tv hm hG).coords d).smooth.differentiableOn (by simp)) z hz
    · have h := hCd d (spliceDataAt G a hm d) (hG d) z hz
      have eR : (spliceDataAt G a hm d).R = R := rfl
      have e1 : (fun w : ℝ × ℝ ↦ stripMap (splicedTransport hH Tu Tv hm hG).matrixMap w d) =
          fun w ↦ (spliceDataAt G a hm d).matrixFun (Tu.coords d) (Tv.coords d)
            (middle.val chordStart d) (orthoVec (middle.val chordStart d))
              (stripParameter w.1, chordParameter w.2) := rfl
      have e2 : (fun w : ℝ × ℝ ↦ rawPt (stripMap (spliceDataAt G a hm d).U w)) =
          fun w ↦ rawMap G a (FullPhysicalPreglue.core G hm) w d := rfl
      rw [e1]
      rw [e2, eR] at h
      have hraw := norm_fderivWithin_apply_le
        ((contDiffOn_rawMap G a (FullPhysicalPreglue.core G hm)).differentiableOn (by simp) z hz) hz d
      have hu := norm_fderivWithin_fixed_matrix_le Tu hTu d (show (z.1 + R, z.2) ∈ S₀ from hz)
      have hv := norm_fderivWithin_fixed_matrix_le Tv hTv d (show (z.1 + -R, z.2) ∈ S₀ from hz)
      refine h.trans ?_
      have hsum : Cd d ≤ ∑ d, Cd d := Finset.single_le_sum (fun i _ ↦ hCd0 i) (Finset.mem_univ d)
      calc Cd d * (‖fderivWithin ℝ (fun w ↦ rawMap G a (FullPhysicalPreglue.core G hm) w d) S₀ z‖ +
            ‖fderivWithin ℝ (stripMap (Tu.coords d).matrix) S₀ (z.1 + R, z.2)‖ +
            ‖fderivWithin ℝ (stripMap (Tv.coords d).matrix) S₀ (z.1 + -R, z.2)‖ + 1)
          ≤ Cd d * (max Λ₁ (max (2 * Λu) (2 * Λv)) + 2 * Λu + 2 * Λv + 1) := by
            gcongr
            · exact hCd0 d
            · exact hraw.trans hA
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum hAnn
  have hjet := norm_jetAt_le G a (FullPhysicalPreglue.core G hm) (splicedTransport hH Tu Tv hm hG) hz
  linarith

end Family

end JainFirst.Unconditional.StageGluing.Frames.Transport
