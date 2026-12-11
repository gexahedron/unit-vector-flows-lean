module

public import JainFirst.Validation.HomotopyCompositionResidual.WindowFourths
public import JainFirst.Validation.HomotopyCompositionResidual.CentralBand
public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Original physical assembly, not restored-frame estimates. The final norm
comparison quantifies over MemLp of the literal weighted vector. It never
uses the zero-valued real lpNorm fallback for an inadmissible function.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Validation.HomotopyCompositionResidual

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Validation.CompositionWindowFourths JainFirst.Validation.CompositionCentralResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Pt" => (ℝ × ℝ)
local notation "IS" => 𝓘(ℝ, Pt)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => (Measure.restrict (volume : Measure Pt) openStrip)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
local notation "CoreBand" => (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Ioo (0 : ℝ) 1))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem physicalWindow_eq (a : ℝ) :
    physicalWindow a = Icc a (a + 1) ×ˢ Ioo (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hq
    have hs : q.1 + a ∈ Icc a (a + 1) :=
      ⟨by linarith [hq'.1.1], by linarith [hq'.1.2]⟩
    exact ⟨hs, by simpa only [shift, Prod.snd_add, add_zero] using hq'.2⟩
  · intro hz
    refine ⟨(z.1 - a, z.2), ⟨⟨?_, ?_⟩, hz.2⟩, ?_⟩
    · change 0 ≤ z.1 - a
      linarith [hz.1.1]
    · change z.1 - a ≤ 1
      linarith [hz.1.2]
    · apply Prod.ext
      · exact sub_add_cancel _ _
      · exact add_zero _

/-- Translate both actual derivatives, the whole target Hamiltonian
slice and the same structural action across a strict exterior germ. -/
private theorem nativeResidual_zero_of_shifted_germ
    {DH D : ContinuationData form} (U : C(Sq, M))
    {lo up : ChordInterval → Set M} {i o : C(ChordInterval, M)}
    (u : ContinuationStrip D lo up i o)
    {z : Pt} {a : ℝ} (hq : z + (a, 0) ∈ openStrip)
    (hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u.map (w + (a, 0)))
    (hH : (fun y : M ↦ DH.hamiltonian (z, y)) =
      (fun y : M ↦ D.hamiltonian (z + (a, 0), y)))
    (hJ : ∀ x : M, DH.complexStructure.tangentEndomorphism (z, x) =
      D.complexStructure.tangentEndomorphism (z + (a, 0), x)) :
    (continuationNativeResidual DH U z : E) = 0 := by
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hn : closedStrip ∈ 𝓝 (z + (a, 0)) :=
    mem_of_superset (hOpen.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hu := (u.smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have ht : HasMFDerivAt IS IS (fun w : Pt ↦ w + (a, 0)) z
      (ContinuousLinearMap.id ℝ Pt) :=
    ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
  have hx : stripMap U z = stripMap u.map (z + (a, 0)) := hg.eq_of_nhds
  have hd : (mfderiv IS I (stripMap U) z : Pt →L[ℝ] E) =
      mfderiv IS I (stripMap u.map) (z + (a, 0)) := by
    rw [hg.mfderiv_eq (I := IS) (I' := I)]
    exact (hu.hasMFDerivAt.comp z ht).mfderiv.trans (ContinuousLinearMap.comp_id _)
  unfold continuationNativeResidual continuationTimeDerivative
  rw [hd, hx, hJ, hH]
  exact u.equation _ hq

private theorem direction_zero_of_outside_unit
    {A : StripData form} {O K : Set M}
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (c : HilbertParameters) {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1)
    (t : ℝ) (x : M) : F.perturbation c ((s, t), x) = 0 := by
  by_cases hneg : s ≤ 0
  · exact perturbation_zero_negative F c hneg t x
  · have hpos : 1 ≤ s := by
      by_contra! h
      exact hs ⟨(lt_of_not_ge hneg).le, h.le⟩
    exact perturbation_zero_positive F c hpos t x

/-- The actual physical residual is identically zero away from the three
disjoint bands. The protected exterior germ is the literal #311 one. -/
theorem original_composition_physical_zero_off_three
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M}
    {x g y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g)
    (i : M → V) {T : ℝ} (hT : 3 ≤ T) (U : C(Sq, M))
    (hLeft : ∀ z ∈ closedStrip, z.1 ≤ -1 →
      stripMap U z = stripMap u₁.map (z + (T, 0)))
    (hRight : ∀ z ∈ closedStrip, 1 ≤ z.1 →
      stripMap U z = stripMap u₂.map (z - (T, 0))) :
    ∀ z ∈ openStrip, z ∉ CoreBand ∪ (physicalWindow (-T) ∪ physicalWindow T) →
      physicalResidual i (translatedData Kplus Kminus bplus bminus T c) U z = 0 := by
  rintro ⟨s, t⟩ hz ho
  let z : Pt := (s, t)
  let DH := translatedData Kplus Kminus bplus bminus T c
  let D0 := data Kplus Kminus bplus bminus T
  have hT₁ : 1 ≤ T := by linarith
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hJ0 : DH.complexStructure = D0.complexStructure :=
    (translatedData_sameComplexStructure Kplus Kminus bplus bminus T c).trans
      (data_sameComplexStructure Kplus Kminus bplus bminus T).symm
  have hOldL : s + T ∉ Icc (0 : ℝ) 1 := by
    intro h
    apply ho
    right
    left
    rw [physicalWindow_eq]
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hz⟩
  have hOldR : s - T ∉ Icc (0 : ℝ) 1 := by
    intro h
    apply ho
    right
    right
    rw [physicalWindow_eq]
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hz⟩
  have hs : s < -1 ∨ 1 < s := by
    by_cases h : s < -1
    · exact Or.inl h
    · right
      by_contra! h'
      exact ho (Or.inl ⟨⟨le_of_not_gt h, h'⟩, hz⟩)
  have hV : (continuationNativeResidual DH U z : E) = 0 := by
    rcases hs with hL | hR
    · have hq : z + (T, 0) = (s + T, t) := Prod.ext rfl (add_zero _)
      have hqo : z + (T, 0) ∈ openStrip := by rw [hq]; exact hz
      have hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u₁.map (w + (T, 0)) := by
        filter_upwards [hOpen.mem_nhds hz,
          continuous_fst.continuousAt.eventually_lt continuousAt_const hL] with w hw hl
        exact hLeft w (Ioo_subset_Icc_self hw) hl.le
      have hH : (fun v : M ↦ DH.hamiltonian (z, v)) =
          (fun v : M ↦ (Kplus.data bplus).hamiltonian (z + (T, 0), v)) := by
        funext v
        rw [hq]
        have h := translatedData_left_error Kplus Kminus bplus bminus c hT₁
          (r := s + T) (by linarith) t v
        rw [add_sub_cancel_right, direction_zero_of_outside_unit Kplus c.1 hOldL t v,
          mul_zero, neg_zero] at h
        exact sub_eq_zero.mp h
      have hJ (v : M) : DH.complexStructure.tangentEndomorphism (z, v) =
          (Kplus.data bplus).complexStructure.tangentEndomorphism (z + (T, 0), v) := by
        rw [hJ0, hq]
        exact data_structure_member Kplus Kminus Kplus bplus bminus bplus T s (s + T) t v
      exact nativeResidual_zero_of_shifted_germ U u₁ hqo hg hH hJ
    · have hq : z + (-T, 0) = (s - T, t) := by
        apply Prod.ext
        · change s + -T = s - T
          rw [sub_eq_add_neg]
        · exact add_zero _
      have hqo : z + (-T, 0) ∈ openStrip := by rw [hq]; exact hz
      have hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u₂.map (w + (-T, 0)) := by
        filter_upwards [hOpen.mem_nhds hz,
          continuousAt_const.eventually_lt continuous_fst.continuousAt hR] with w hw hr
        simpa [sub_eq_add_neg] using hRight w (Ioo_subset_Icc_self hw) hr.le
      have hH : (fun v : M ↦ DH.hamiltonian (z, v)) =
          (fun v : M ↦ (Kminus.data bminus).hamiltonian (z + (-T, 0), v)) := by
        funext v
        rw [hq]
        have h := translatedData_right_error Kplus Kminus bplus bminus c hT₁
          (r := s - T) (by linarith) t v
        rw [sub_add_cancel, direction_zero_of_outside_unit Kminus c.2 hOldR t v,
          mul_zero, neg_zero] at h
        exact sub_eq_zero.mp h
      have hJ (v : M) : DH.complexStructure.tangentEndomorphism (z, v) =
          (Kminus.data bminus).complexStructure.tangentEndomorphism (z + (-T, 0), v) := by
        rw [hJ0, hq]
        exact data_structure_member Kplus Kminus Kminus bplus bminus bminus T s (s - T) t v
      exact nativeResidual_zero_of_shifted_germ U u₂ hqo hg hH hJ
  change physicalResidual i DH U z = 0
  unfold physicalResidual
  rw [hV, map_zero]

def weightedPhysical (δ : ℝ) (R : Pt → V) (z : Pt) : V :=
  Real.exp (δ * |z.1|) • R z

omit [NormedSpace ℝ V] in
private theorem norm_L4_eq_fourth_root (f : Pt → V) (hf : MemLp f 4 ν) :
    ‖hf.toLp f‖ = (∫ z, ‖f z‖ ^ (4 : ℕ) ∂ν) ^ (1 / 4 : ℝ) := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable] <;>
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div]

private theorem three_band_L4
    {δ μ T B J : ℝ} {R : Pt → V} (hT : 3 ≤ T)
    (hJ : 0 ≤ J) (hf : MemLp (weightedPhysical δ R) 4 ν)
    (hCore : ∀ z ∈ CoreBand, ‖weightedPhysical δ R z‖ ≤ B * Real.exp (-(μ * T)))
    (hWin : (∫ z in physicalWindow (-T) ∪ physicalWindow T, weightedFourth δ R z ∂ν) =
      Real.exp (4 * (δ - 1) * T) * J)
    (hOff : ∀ z ∈ openStrip, z ∉ CoreBand ∪ (physicalWindow (-T) ∪ physicalWindow T) →
      R z = 0) :
    ‖hf.toLp (weightedPhysical δ R)‖ ≤
      (2 * B ^ (4 : ℕ) + J) ^ (1 / 4 : ℝ) * Real.exp (-(min μ (1 - δ) * T)) := by
  let F := weightedFourth δ R
  let W := physicalWindow (-T) ∪ physicalWindow T
  let S := CoreBand ∪ W
  let κ := min μ (1 - δ)
  let Q := 2 * B ^ (4 : ℕ) + J
  have hF : Integrable F ν := hf.integrable_norm_pow (by norm_num)
  have hCore0 : CoreBand = residualWindow 0 := by
    change Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1) =
      Set.prod (Icc ((0 : ℝ) - 1) ((0 : ℝ) + 1)) (Ioo (0 : ℝ) 1)
    simp only [zero_sub, zero_add]
  have hmC : MeasurableSet CoreBand := measurableSet_Icc.prod measurableSet_Ioo
  have hmW : MeasurableSet W := by
    dsimp [W]
    rw [physicalWindow_eq, physicalWindow_eq]
    exact (measurableSet_Icc.prod measurableSet_Ioo).union
      (measurableSet_Icc.prod measurableSet_Ioo)
  have hmS : MeasurableSet S := hmC.union hmW
  have hd : Disjoint CoreBand W := by
    refine Set.disjoint_left.2 ?_
    intro z hc hw
    change z ∈ physicalWindow (-T) ∪ physicalWindow T at hw
    rw [physicalWindow_eq, physicalWindow_eq] at hw
    rcases hw with hl | hr
    · linarith [hc.1.1, hl.1.2]
    · linarith [hc.1.2, hr.1.1]
  have hSplit : ∫ z, F z ∂ν = (∫ z in CoreBand, F z ∂ν) + ∫ z in W, F z ∂ν := by
    calc
      _ = ∫ z, S.indicator F z ∂ν := by
        apply integral_congr_ae
        filter_upwards [JainFirst.Floer.openStrip_ae] with z hz
        by_cases hs : z ∈ S
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs]
          simp [F, weightedFourth, hOff z hz hs]
      _ = ∫ z in S, F z ∂ν := integral_indicator hmS
      _ = _ := setIntegral_union hd hmW hF.integrableOn hF.integrableOn
  have hCvol : ν CoreBand = 2 := by rw [hCore0, measure_residualWindow]
  have hCfin : ν CoreBand ≠ ⊤ := by rw [hCvol]; norm_num
  have hCbound :
      (∫ z in CoreBand, F z ∂ν) ≤ 2 * (B * Real.exp (-(μ * T))) ^ (4 : ℕ) := by
    have hCint : IntegrableOn (fun _ : Pt ↦ (B * Real.exp (-(μ * T))) ^ (4 : ℕ)) CoreBand ν :=
      integrableOn_const hCfin
    calc
      _ ≤ ∫ _ in CoreBand, (B * Real.exp (-(μ * T))) ^ (4 : ℕ) ∂ν := by
        refine setIntegral_mono_on hF.integrableOn hCint hmC ?_
        intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (hCore z hz) 4
      _ = _ := by
        rw [setIntegral_const, measureReal_def, hCvol]
        norm_num [smul_eq_mul]
  have hT₀ : 0 ≤ T := by linarith
  have hE₁ : Real.exp (-(μ * T)) ≤ Real.exp (-(κ * T)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hT₀))
  have hE₂ : Real.exp (4 * (δ - 1) * T) ≤ Real.exp (-(κ * T)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right μ (1 - δ)) hT₀
    norm_num <;> nlinarith only [h]
  have hBC :
      2 * (B * Real.exp (-(μ * T))) ^ (4 : ℕ) ≤
        (2 * B ^ (4 : ℕ)) * Real.exp (-(κ * T)) ^ (4 : ℕ) := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hE₁ 4) (by positivity)
  have hBW := mul_le_mul_of_nonneg_right hE₂ hJ
  have hMass : (∫ z, F z ∂ν) ≤ Q * Real.exp (-(κ * T)) ^ (4 : ℕ) := by
    have hWin' : (∫ z in W, F z ∂ν) = Real.exp (4 * (δ - 1) * T) * J := hWin
    rw [hSplit, hWin']
    refine (add_le_add hCbound le_rfl).trans ((add_le_add hBC hBW).trans_eq ?_)
    dsimp [Q]
    ring
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg (by norm_num) (by positivity)) hJ
  have hI : 0 ≤ ∫ z, F z ∂ν := by
    apply integral_nonneg
    intro z
    exact pow_nonneg (norm_nonneg (weightedPhysical δ R z)) _
  rw [norm_L4_eq_fourth_root]
  change (∫ z, F z ∂ν) ^ (1 / 4 : ℝ) ≤ Q ^ (1 / 4 : ℝ) * Real.exp (-(κ * T))
  refine (Real.rpow_le_rpow hI hMass (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow hQ (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (Real.exp_nonneg _)]
  norm_num

/-- The same original physical target, for one original composition pair.
The proof uses the canonical L4 class, when available, of precisely this
weighted ambient residual. The theorem is deliberately not a producer
of that class, nor a theorem about the restored frame norm. -/
theorem original_composition_three_piece_physical_L4
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    (hH : ∀ t x, A.hamiltonian (t, x) = 0)
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {L₀ L₁ : Set M} (g : HamiltonianChord A L₀ L₁)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ V)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M} {x y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g.val x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g.val)
    {μ : ℝ} (hμ : 0 < μ)
    (hJets₁ : ContinuationEndJetsAt u₁ false g.val μ)
    (hJets₂ : ContinuationEndJetsAt u₂ true g.val μ)
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (U : ℝ → C(Sq, M))
    (hPre : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn IS I ∞ (stripMap (U T)) closedStrip ∧
      EqOn (stripMap (U T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) Buffer ∧
      ∀ q ∈ Buffer,
        stripMap u₁.map (q + (T, 0)) ∈ ψ.source ∧
        stripMap u₂.map (q - (T, 0)) ∈ ψ.source ∧
        TauCeti.Floer.preglue (fun _ ↦ (0 : V)) (ψ ∘ stripMap u₁.map)
          (ψ ∘ stripMap u₂.map) T q ∈ ψ.target)
    (hExterior : ∀ᶠ T : ℝ in atTop,
      (∀ z ∈ closedStrip, z.1 ≤ -1 → stripMap (U T) z = stripMap u₁.map (z + (T, 0))) ∧
      (∀ z ∈ closedStrip, 1 ≤ z.1 → stripMap (U T) z = stripMap u₂.map (z - (T, 0))))
    (hIntL : IntegrableOn
      (referenceFourth δ (-1)
        (physicalDirection i (Kplus.data bplus) u₁.map (Kplus.perturbation c.1)))
      referenceWindow volume)
    (hIntR : IntegrableOn
      (referenceFourth δ 1
        (physicalDirection i (Kminus.data bminus) u₂.map (Kminus.perturbation c.2)))
      referenceWindow volume) :
    ∃ C ≥ (0 : ℝ), 0 < min μ (1 - δ) ∧ ∀ᶠ T : ℝ in atTop,
      ∀ hf : MemLp (weightedPhysical δ (physicalResidual i
          (translatedData Kplus Kminus bplus bminus T c) (U T))) 4 ν,
        ‖hf.toLp (weightedPhysical δ (physicalResidual i
          (translatedData Kplus Kminus bplus bminus T c) (U T)))‖ ≤
            C * Real.exp (-(min μ (1 - δ) * T)) := by
  let JL := ∫ q in referenceWindow, referenceFourth δ (-1)
    (physicalDirection i (Kplus.data bplus) u₁.map (Kplus.perturbation c.1)) q
  let JR := ∫ q in referenceWindow, referenceFourth δ 1
    (physicalDirection i (Kminus.data bminus) u₂.map (Kminus.perturbation c.2)) q
  have hJL : 0 ≤ JL := integral_nonneg
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hJR : 0 ≤ JR := integral_nonneg
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _))
  obtain ⟨B, hB, hCore⟩ := original_composition_central_weighted_physical_residual
    Kplus Kminus bplus bminus c hH g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁
    u₁ u₂ hμ hJets₁ hJets₂ i hδ₀ U hPre
  refine ⟨(2 * B ^ (4 : ℕ) + (JL + JR)) ^ (1 / 4 : ℝ), by positivity,
    lt_min hμ (by linarith), ?_⟩
  filter_upwards [hCore, hExterior] with T ht hex
  intro hf
  have hT : 2 < T := by linarith [ht.1]
  have hWin := original_composition_two_windows_weighted_fourths
    Kplus Kminus bplus bminus c u₁ u₂ i δ T hT (U T) hex.1 hex.2 hIntL hIntR
  have hOff := original_composition_physical_zero_off_three
    Kplus Kminus bplus bminus c u₁ u₂ i ht.1 (U T) hex.1 hex.2
  exact three_band_L4 ht.1 (add_nonneg hJL hJR) hf ht.2 hWin hOff

omit [NormedSpace ℝ V] in
/-- Maxima of constants and thresholds and the minimum of the actual row
rates over the supplied finite carrier; the inserted values 0,0,1 also
handle the empty original carrier. This does not choose any new row,
weight, physical function, or gauge. -/
theorem finite_original_composition_physical_L4
    {B : Type} [Fintype B] (f : B → ℝ → Pt → V)
    (μ : B → ℝ) {δ : ℝ} (hδ : δ < 1) (hμ : ∀ b, 0 < μ b)
    (hRows : ∀ b : B, ∃ C ≥ (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ hf : MemLp (f b T) 4 ν,
        ‖hf.toLp (f b T)‖ ≤ C * Real.exp (-(min (μ b) (1 - δ) * T))) :
    ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T₀ ≥ (0 : ℝ),
      ∀ (b : B) (T : ℝ), T₀ ≤ T → ∀ hf : MemLp (f b T) 4 ν,
        ‖hf.toLp (f b T)‖ ≤ C * Real.exp (-(κ * T)) := by
  classical
  choose C _hC hRow using hRows
  have hTail (b : B) :
      ∃ t : ℝ, ∀ T : ℝ, t ≤ T → ∀ hf : MemLp (f b T) 4 ν,
        ‖hf.toLp (f b T)‖ ≤ C b * Real.exp (-(min (μ b) (1 - δ) * T)) :=
    eventually_atTop.mp (hRow b)
  choose t ht using hTail
  let kb (b : B) := min (μ b) (1 - δ)
  let Kset : Finset ℝ := insert 1 (Finset.univ.image kb)
  let Cset : Finset ℝ := insert 0 (Finset.univ.image C)
  let Tset : Finset ℝ := insert 0 (Finset.univ.image t)
  have nK : (1 : ℝ) ∈ Kset := by simp [Kset]
  have nC : (0 : ℝ) ∈ Cset := by simp [Cset]
  have nT : (0 : ℝ) ∈ Tset := by simp [Tset]
  let k := Kset.min' ⟨1, nK⟩
  let CM := Cset.max' ⟨0, nC⟩
  let TM := Tset.max' ⟨0, nT⟩
  have hk : 0 < k := by
    apply (Finset.lt_min'_iff _ _).2
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · norm_num
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact lt_min (hμ b) (by linarith)
  have hCM : 0 ≤ CM := Finset.le_max' Cset 0 nC
  have hTM : 0 ≤ TM := Finset.le_max' Tset 0 nT
  refine ⟨k, hk, CM, hCM, TM, hTM, ?_⟩
  intro b T hT hf
  have htb : t b ≤ TM :=
    Finset.le_max' Tset (t b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ b)))
  have hCb : C b ≤ CM :=
    Finset.le_max' Cset (C b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C (Finset.mem_univ b)))
  have hkb : k ≤ kb b :=
    Finset.min'_le Kset (kb b)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem kb (Finset.mem_univ b)))
  have hExp : Real.exp (-(kb b * T)) ≤ Real.exp (-(k * T)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hkb (hTM.trans hT)))
  exact (ht b T (htb.trans hT) hf).trans
    (mul_le_mul hCb hExp (Real.exp_nonneg _) hCM)

end JainFirst.Validation.HomotopyCompositionResidual

/-- info: 'JainFirst.Validation.HomotopyCompositionResidual.original_composition_three_piece_physical_L4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.HomotopyCompositionResidual.original_composition_three_piece_physical_L4

/-- info: 'JainFirst.Validation.HomotopyCompositionResidual.finite_original_composition_physical_L4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.HomotopyCompositionResidual.finite_original_composition_physical_L4
