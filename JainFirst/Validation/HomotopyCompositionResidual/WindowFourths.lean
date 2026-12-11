module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two comparison windows of the original physical composition preglue.
The exterior identities are the literal #311 inputs. The central splice is
not in this theorem. Integrability is only for the two FIXED reference
densities (continuous on the original compact rectangles).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Validation.CompositionWindowFourths

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Pt" => (ℝ × ℝ)
local notation "IS" => 𝓘(ℝ, Pt)
local notation "Sq" => ChordInterval × ChordInterval

def referenceWindow : Set Pt := Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

def shift (a : ℝ) (q : Pt) : Pt := q + (a, 0)

def physicalWindow (a : ℝ) : Set Pt := shift a '' referenceWindow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weightedFourth (δ : ℝ) (R : Pt → V) (z : Pt) : ℝ :=
  ‖Real.exp (δ * |z.1|) • R z‖ ^ (4 : ℕ)

def referenceFourth (δ k : ℝ) (B : Pt → V) (q : Pt) : ℝ :=
  Real.exp (4 * δ * (k * q.1)) * ‖B q‖ ^ (4 : ℕ)

private theorem referenceWindow_measurable : MeasurableSet referenceWindow :=
  measurableSet_Icc.prod measurableSet_Ioo

private theorem shift_preserving (a : ℝ) :
    MeasurePreserving (shift a) (volume : Measure Pt) volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod] at h
  convert h using 1
  ext z <;> simp [shift]

private theorem shift_embedding (a : ℝ) : MeasurableEmbedding (shift a) :=
  (Homeomorph.addRight (a, (0 : ℝ))).measurableEmbedding

private theorem window_open (a : ℝ) : physicalWindow a ⊆ openStrip := by
  rintro _ ⟨q, hq, rfl⟩
  have ht : q.2 ∈ Ioo (0 : ℝ) 1 := hq.2
  change (shift a q).2 ∈ Ioo (0 : ℝ) 1
  simpa only [shift, Prod.snd_add, add_zero] using ht

private theorem window_fourth {δ T a k : ℝ} {R B : Pt → V}
    (hR : ∀ q ∈ referenceWindow, R (shift a q) = Real.exp (-T) • B q)
    (hs : ∀ q ∈ referenceWindow, |(shift a q).1| = T + k * q.1)
    (hB : IntegrableOn (referenceFourth δ k B) referenceWindow volume) :
    IntegrableOn (weightedFourth δ R) (physicalWindow a) volume ∧
    (∫ z in physicalWindow a, weightedFourth δ R z) =
      Real.exp (4 * (δ - 1) * T) * ∫ q in referenceWindow, referenceFourth δ k B q := by
  let c := Real.exp (4 * (δ - 1) * T)
  have hEq (q : Pt) (hq : q ∈ referenceWindow) :
      weightedFourth δ R (shift a q) = c * referenceFourth δ k B q := by
    have hExp :
        (↑(4 : ℕ) : ℝ) * (δ * |(shift a q).1| + -T) =
          4 * (δ - 1) * T + 4 * δ * (k * q.1) := by
      rw [hs q hq]
      norm_num <;> ring
    unfold weightedFourth referenceFourth c
    rw [hR q hq, smul_smul, ← Real.exp_add, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul,
      hExp, Real.exp_add, mul_assoc]
  have hInt : Integrable ((weightedFourth δ R) ∘ shift a)
      ((volume : Measure Pt).restrict referenceWindow) := by
    change Integrable (referenceFourth δ k B)
      ((volume : Measure Pt).restrict referenceWindow) at hB
    refine (hB.const_mul c).congr ?_
    exact (ae_restrict_iff' referenceWindow_measurable).2
      (Eventually.of_forall fun q hq ↦ (hEq q hq).symm)
  constructor
  · exact (((shift_preserving a).restrict_image_emb
      (shift_embedding a) referenceWindow).integrable_comp_emb (shift_embedding a)).mp hInt
  · change (∫ z in shift a '' referenceWindow, weightedFourth δ R z) = _
    rw [(shift_preserving a).setIntegral_image_emb (shift_embedding a)
        (weightedFourth δ R) referenceWindow]
    rw [setIntegral_congr_fun referenceWindow_measurable hEq, integral_const_mul]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

def physicalResidual (i : M → V) (D : ContinuationData form)
    (U : C(Sq, M)) (z : Pt) : V :=
  mfderiv I 𝓘(ℝ, V) i (stripMap U z) (continuationNativeResidual D U z)

def physicalDirection (i : M → V) (D : ContinuationData form)
    (U : C(Sq, M)) (P : ContinuationHamiltonian I M) (z : Pt) : V :=
  mfderiv I 𝓘(ℝ, V) i (stripMap U z) (continuationHamiltonianDirection D U P z)

private theorem native_window_readback (i : M → V)
    {D0 DH D : ContinuationData form} {P0 P : ContinuationHamiltonian I M}
    (U : C(Sq, M)) {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (u : ContinuationStrip D lower upper input output)
    {z : Pt} {a r : ℝ}
    (hq : z + (a, 0) ∈ openStrip)
    (hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u.map (w + (a, 0)))
    (hH : (fun y : M ↦ D0.hamiltonian (z, y)) =
      (fun y : M ↦ D.hamiltonian (z + (a, 0), y)))
    (hJ : ∀ x : M, D0.complexStructure.tangentEndomorphism (z, x) =
      D.complexStructure.tangentEndomorphism (z + (a, 0), x))
    (hP : (fun y : M ↦ P0 (z, y)) = (fun y : M ↦ P (z + (a, 0), y)))
    (hAffine : (continuationNativeResidual DH U z : E) =
      continuationNativeResidual D0 U z + r • continuationHamiltonianDirection D0 U P0 z) :
    physicalResidual i DH U z = r • physicalDirection i D u.map P (z + (a, 0)) := by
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
  have hBase : (continuationNativeResidual D0 U z : E) = 0 := by
    unfold continuationNativeResidual continuationTimeDerivative
    rw [hd, hx, hJ, hH]
    exact u.equation _ hq
  have hDir : (continuationHamiltonianDirection D0 U P0 z : E) =
      continuationHamiltonianDirection D u.map P (z + (a, 0)) := by
    unfold continuationHamiltonianDirection
    rw [hx, hJ, hP]
  unfold physicalResidual physicalDirection
  rw [hAffine, hBase, zero_add, hDir, hx, map_smul]

/-- Exact fourth-power physical integral on the two original translated
comparison windows. The real density has the original centred weight;
the restricted measure is the original open-strip volume. The passes
through the two fixed reference densities contain no assumption on U's
residual, and no restored frame or central-splice bound. -/
theorem original_composition_two_windows_weighted_fourths
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M}
    {x g y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g)
    (i : M → V) (δ T : ℝ) (hT : 2 < T) (U : C(Sq, M))
    (hLeft : ∀ z ∈ closedStrip, z.1 ≤ -1 →
      stripMap U z = stripMap u₁.map (z + (T, 0)))
    (hRight : ∀ z ∈ closedStrip, 1 ≤ z.1 →
      stripMap U z = stripMap u₂.map (z - (T, 0)))
    (hIntL : IntegrableOn
      (referenceFourth δ (-1)
        (physicalDirection i (Kplus.data bplus) u₁.map (Kplus.perturbation c.1)))
      referenceWindow volume)
    (hIntR : IntegrableOn
      (referenceFourth δ 1
        (physicalDirection i (Kminus.data bminus) u₂.map (Kminus.perturbation c.2)))
      referenceWindow volume) :
    (∫ z in physicalWindow (-T) ∪ physicalWindow T,
      weightedFourth δ (physicalResidual i
        (translatedData Kplus Kminus bplus bminus T c) U) z
          ∂(volume.restrict openStrip)) =
      Real.exp (4 * (δ - 1) * T) *
        ((∫ q in referenceWindow, referenceFourth δ (-1)
            (physicalDirection i (Kplus.data bplus) u₁.map (Kplus.perturbation c.1)) q) +
          ∫ q in referenceWindow, referenceFourth δ 1
            (physicalDirection i (Kminus.data bminus) u₂.map (Kminus.perturbation c.2)) q) := by
  let D0 := data Kplus Kminus bplus bminus T
  let DH := translatedData Kplus Kminus bplus bminus T c
  let P0 := translatedPerturbation Kplus Kminus T c
  let R := physicalResidual i DH U
  let B₁ := physicalDirection i (Kplus.data bplus) u₁.map (Kplus.perturbation c.1)
  let B₂ := physicalDirection i (Kminus.data bminus) u₂.map (Kminus.perturbation c.2)
  have hT₁ : 1 ≤ T := by linarith
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hL : ∀ q ∈ referenceWindow, R (shift (-T) q) = Real.exp (-T) • B₁ q := by
    rintro ⟨s, t⟩ hq
    have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
    have ht : t ∈ Ioo (0 : ℝ) 1 := hq.2
    let z : Pt := (s - T, t)
    have hz : z ∈ openStrip := ht
    have hzshift : shift (-T) (s, t) = z := by
      ext <;> simp [shift, z, sub_eq_add_neg]
    have hback : z + (T, 0) = (s, t) := by ext <;> simp [z]
    have hq' : z + (T, 0) ∈ openStrip := by rw [hback]; exact ht
    have hlt : z.1 < -1 := by dsimp [z]; linarith [hs.2]
    have hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u₁.map (w + (T, 0)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuous_fst.continuousAt.eventually_lt continuousAt_const hlt] with w hw hl
      exact hLeft w (Ioo_subset_Icc_self hw) hl.le
    have hnear : s - T ≤ T := by linarith [hs.2]
    have hOpp : s - T - T ≤ 0 := by linarith [hs.2]
    have hH : (fun v : M ↦ D0.hamiltonian (z, v)) =
        (fun v : M ↦ (Kplus.data bplus).hamiltonian (z + (T, 0), v)) := by
      funext v
      rw [hback]
      simpa [D0, z] using
        data_hamiltonian_left Kplus Kminus bplus bminus hT₁ hnear t v
    have hJ (v : M) : D0.complexStructure.tangentEndomorphism (z, v) =
        (Kplus.data bplus).complexStructure.tangentEndomorphism (z + (T, 0), v) := by
      rw [hback]
      exact data_structure_member Kplus Kminus Kplus bplus bminus bplus T (s - T) s t v
    have hP : (fun v : M ↦ P0 (z, v)) =
        (fun v : M ↦ Kplus.perturbation c.1 (z + (T, 0), v)) := by
      funext v
      rw [hback]
      change neckPerturbation (Kplus.perturbation c.1) (Kminus.perturbation c.2) T
        ((s - T, t), v) = Kplus.perturbation c.1 ((s, t), v)
      rw [neckPerturbation_apply, gate_eq_one hT₁, one_mul,
        perturbation_zero_negative Kminus c.2 hOpp t v, add_zero, sub_add_cancel]
    have hA : (continuationNativeResidual DH U z : E) =
        continuationNativeResidual D0 U z +
          relativeScale T • continuationHamiltonianDirection D0 U P0 z :=
      translatedData_residual Kplus Kminus bplus bminus T c U z
    rw [hzshift]
    simpa only [R, B₁, hback, relativeScale_eq_exp hT₁] using
      native_window_readback i U u₁ hq' hg hH hJ hP hA
  have hR : ∀ q ∈ referenceWindow, R (shift T q) = Real.exp (-T) • B₂ q := by
    rintro ⟨s, t⟩ hq
    have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
    have ht : t ∈ Ioo (0 : ℝ) 1 := hq.2
    let z : Pt := (s + T, t)
    have hz : z ∈ openStrip := ht
    have hzshift : shift T (s, t) = z := by ext <;> simp [shift, z]
    have hback : z + (-T, 0) = (s, t) := by
      apply Prod.ext
      · change (s + T) + -T = s
        ring
      · exact add_zero _
    have hq' : z + (-T, 0) ∈ openStrip := by rw [hback]; exact ht
    have hlt : 1 < z.1 := by dsimp [z]; linarith [hs.1]
    have hg : stripMap U =ᶠ[𝓝 z] fun w : Pt ↦ stripMap u₂.map (w + (-T, 0)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuousAt_const.eventually_lt continuous_fst.continuousAt hlt] with w hw hl
      simpa [sub_eq_add_neg] using hRight w (Ioo_subset_Icc_self hw) hl.le
    have hnear : 1 - T ≤ s + T := by linarith [hs.1]
    have hOpp : 1 ≤ s + T + T := by linarith [hs.1]
    have hH : (fun v : M ↦ D0.hamiltonian (z, v)) =
        (fun v : M ↦ (Kminus.data bminus).hamiltonian (z + (-T, 0), v)) := by
      funext v
      rw [hback]
      simpa [D0, z] using
        data_hamiltonian_right Kplus Kminus bplus bminus hT₁ hnear t v
    have hJ (v : M) : D0.complexStructure.tangentEndomorphism (z, v) =
        (Kminus.data bminus).complexStructure.tangentEndomorphism (z + (-T, 0), v) := by
      rw [hback]
      exact data_structure_member Kplus Kminus Kminus bplus bminus bminus T (s + T) s t v
    have hP : (fun v : M ↦ P0 (z, v)) =
        (fun v : M ↦ Kminus.perturbation c.2 (z + (-T, 0), v)) := by
      funext v
      rw [hback]
      change neckPerturbation (Kplus.perturbation c.1) (Kminus.perturbation c.2) T
        ((s + T, t), v) = Kminus.perturbation c.2 ((s, t), v)
      rw [neckPerturbation_apply, gate_eq_one hT₁, one_mul,
        perturbation_zero_positive Kplus c.1 hOpp t v, zero_add, add_sub_cancel_right]
    have hA : (continuationNativeResidual DH U z : E) =
        continuationNativeResidual D0 U z +
          relativeScale T • continuationHamiltonianDirection D0 U P0 z :=
      translatedData_residual Kplus Kminus bplus bminus T c U z
    rw [hzshift]
    simpa only [R, B₂, hback, relativeScale_eq_exp hT₁] using
      native_window_readback i U u₂ hq' hg hH hJ hP hA
  have hsL (q : Pt) (hq : q ∈ referenceWindow) :
      |(shift (-T) q).1| = T + (-1 : ℝ) * q.1 := by
    change |q.1 + -T| = _
    have hq₁ : q.1 ≤ 1 := hq.1.2
    rw [abs_of_nonpos (by linarith)]
    ring
  have hsR (q : Pt) (hq : q ∈ referenceWindow) :
      |(shift T q).1| = T + 1 * q.1 := by
    change |q.1 + T| = _
    have hq₀ : 0 ≤ q.1 := hq.1.1
    rw [abs_of_nonneg (by linarith)]
    ring
  obtain ⟨hIL, hEL⟩ := window_fourth hL hsL hIntL
  obtain ⟨hIR, hER⟩ := window_fourth hR hsR hIntR
  have hdis : Disjoint (physicalWindow (-T)) (physicalWindow T) := by
    refine Set.disjoint_left.2 ?_
    intro z hz₁ hz₂
    obtain ⟨p, hp, e₁⟩ := hz₁
    obtain ⟨q, hq, e₂⟩ := hz₂
    have he : p.1 + -T = q.1 + T := congrArg Prod.fst (e₁.trans e₂.symm)
    have hp₁ : p.1 ≤ 1 := hp.1.2
    have hq₀ : 0 ≤ q.1 := hq.1.1
    linarith
  have hmeas : MeasurableSet (physicalWindow T) :=
    (shift_embedding T).measurableSet_image' referenceWindow_measurable
  change (∫ z, weightedFourth δ R z
      ∂((volume.restrict openStrip).restrict (physicalWindow (-T) ∪ physicalWindow T))) = _
  rw [Measure.restrict_restrict_of_subset (union_subset (window_open (-T)) (window_open T))]
  rw [setIntegral_union hdis hmeas hIL hIR, hEL, hER, mul_add]

end JainFirst.Validation.CompositionWindowFourths

/-- info: 'JainFirst.Validation.CompositionWindowFourths.original_composition_two_windows_weighted_fourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.CompositionWindowFourths.original_composition_two_windows_weighted_fourths
