module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCommutator

/-!
# Identities of the strip half of the excision (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): the rotation by `θ`
is orthogonal, `cos² θ + sin² θ = 1`. On the full strips:

* `stripA₁₄_stripB₄₁_ae`: `(a₁₄ ∘ b₄₁) w` is, on strip `k`, the jet lift of `sin² θ(dep_k)`;
* `stripA₂₄_stripB₄₂_ae_zero`, `…_succ`: `(a₂₄ ∘ b₄₂) w` is, on strip `k`, the jet lift of `cos² θ(dep_k)`;
* **`stripOne₄`**: `a₁₄ ∘ b₄₁ + a₂₄ ∘ b₄₂ = id` on `X₄` (field `one₄` of the source `ExcisionMaps`), and
  **`stripOne₄Y`** on `Y₄` (field `one₄` of the target `ExcisionMaps`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-! ### Generic jet algebra -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two tail frames of mutually inverse deep frames compose to the square of the cutoff. -/
theorem windowFrame_comp_sq (out : Bool) {start a : ℝ} (ha : start < a) {χ : ℝ → ℝ}
    (hsupp : tsupport χ ⊆ Ioi a) (A B : Point → V →L[ℝ] V)
    (hAB : ∀ q ∈ endDeep out start, ∀ w, A q (B q w) = w) {q : Point} (hq : q ∈ openStrip) :
    (fun r ↦ (windowFrame out χ A r).comp (windowFrame out χ B r)) =ᶠ[𝓝 q]
      windowFrame out (fun s ↦ χ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) := by
  by_cases hd : signedStripTailLength out q ∈ tsupport χ
  · have hqd : start < signedStripTailLength out q := ha.trans (hsupp hd)
    filter_upwards [endDeep_mem_nhds hq hqd] with r hr
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, windowFrame_apply, map_smul, hAB r hr, smul_smul, sq,
      ContinuousLinearMap.id_apply]
  · have h1 := windowFrame_eventually_zero out A hd
    have h2 : signedStripTailLength out q ∉ tsupport (fun s ↦ χ s ^ 2) := fun h ↦
      hd ((tsupport_mul_subset_left (f := χ) (g := χ)).trans subset_rfl (by simpa [sq] using h))
    filter_upwards [h1, windowFrame_eventually_zero out (fun _ ↦ ContinuousLinearMap.id ℝ V) h2]
      with r e1 e2
    rw [e1, e2, ContinuousLinearMap.zero_comp]

/-- Scalar frames compose to the product of the scalars. -/
theorem windowFrame_comp_scalar (out : Bool) (χ : ℝ → ℝ) (r : Point) :
    (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V) r).comp
        (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V) r) =
      windowFrame out (fun s ↦ χ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) r := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, windowFrame_apply, map_smul, smul_smul, sq,
    ContinuousLinearMap.id_apply]

theorem stripCosFrame_eq_windowFrame (ρ : ℝ) :
    stripCosFrame (V := V) ρ = windowFrame false (excisionCos ρ) (fun _ ↦ ContinuousLinearMap.id ℝ V) := by
  funext q
  simp [stripCosFrame, windowFrame, signedStripTailLength]

theorem stripCosFrameRev_eq_windowFrame (ρ : ℝ) :
    stripCosFrameRev (V := V) ρ =
      windowFrame true (excisionCos ρ) (fun _ ↦ ContinuousLinearMap.id ℝ V) := by
  funext q
  simp [stripCosFrameRev, windowFrame, signedStripTailLength]

theorem differentiable_windowFrame_id (out : Bool) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Differentiable ℝ (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V)) :=
  ((hχ.comp (contDiff_signedStripTailLength out)).smul contDiff_const).differentiable (by simp)

/-- **`sin² + cos² = 1` on jets**. -/
theorem stripFibreJetField_sin_sq_add_cos_sq (out : Bool) (ρ : ℝ) (q : Point) (j : V × V × V) :
    stripFibreJetField (windowFrame out (fun s ↦ excisionSin ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j +
      stripFibreJetField (windowFrame out (fun s ↦ excisionCos ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j = j := by
  have hsum : (fun r ↦ windowFrame out (fun s ↦ excisionSin ρ s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V) r +
      windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) r) =
      fun _ ↦ ContinuousLinearMap.id ℝ V := by
    funext r
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, windowFrame_apply, ContinuousLinearMap.id_apply,
      ← add_smul]
    rw [add_comm, excisionCos_sq_add_sin_sq, one_smul]
  have hd₁ := differentiable_windowFrame_id (V := V) out ((contDiff_excisionSin ρ).pow 2) q
  have hd₂ := differentiable_windowFrame_id (V := V) out ((contDiff_excisionCos ρ).pow 2) q
  have hD : fderiv ℝ (windowFrame out (fun s ↦ excisionSin ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V)) q +
      fderiv ℝ (windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V)) q =
      0 := by
    rw [← fderiv_add hd₁ hd₂]
    have : (fun r ↦ windowFrame out (fun s ↦ excisionSin ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) r +
        windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) r) =
        (windowFrame out (fun s ↦ excisionSin ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) +
        windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V)) := rfl
    rw [← this, hsum]
    exact fderiv_const_apply _
  have hv : windowFrame out (fun s ↦ excisionSin ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) q +
      windowFrame out (fun s ↦ excisionCos ρ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) q =
      ContinuousLinearMap.id ℝ V := congrFun hsum q
  rw [stripFibreJetField_apply, stripFibreJetField_apply]
  have e1 := congrArg (fun T ↦ T (1, 0)) hD
  have e2 := congrArg (fun T ↦ T (0, 1)) hD
  simp only [add_apply, zero_apply] at e1 e2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add]
    rw [← add_apply, hv, ContinuousLinearMap.id_apply]
  · simp only [Prod.snd_add, Prod.fst_add]
    rw [show ∀ a b c d : V, a + b + (c + d) = (a + c) + (b + d) from fun a b c d ↦ by abel,
      ← add_apply, ← add_apply, hv, e1,
      ContinuousLinearMap.id_apply, zero_apply, add_zero]
  · simp only [Prod.snd_add]
    rw [show ∀ a b c d : V, a + b + (c + d) = (a + c) + (b + d) from fun a b c d ↦ by abel,
      ← add_apply, ← add_apply, hv, e2,
      ContinuousLinearMap.id_apply, zero_apply, add_zero]

/-- The `cos²` jet lift vanishes beyond `ρ + 1`. -/
theorem stripFibreJetField_cos_sq_eq_zero (out : Bool) {ρ : ℝ} {q : Point}
    (hq : ρ + 1 < signedStripTailLength out q) (j : V × V × V) :
    stripFibreJetField (windowFrame out (fun s ↦ excisionCos ρ s ^ 2)
      (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j = 0 := by
  have hnot : signedStripTailLength out q ∉ tsupport (fun s ↦ excisionCos ρ s ^ 2) := by
    intro h
    have h' := (tsupport_mul_subset_left (f := excisionCos ρ) (g := excisionCos ρ))
      (by simpa [sq] using h)
    have := tsupport_excisionCos_subset h'
    simp only [mem_Iic] at this
    linarith
  have hz : stripFibreJetField (windowFrame out (fun s ↦ excisionCos ρ s ^ 2)
      (fun _ ↦ ContinuousLinearMap.id ℝ V)) q = 0 := by
    rw [stripFibreJetField_congr (windowFrame_eventually_zero out
      (fun _ ↦ ContinuousLinearMap.id ℝ V) hnot)]
    refine ContinuousLinearMap.ext fun j ↦ ?_
    simp [stripFibreJetField_apply]
  rw [hz]
  rfl

/-- The jet lift of a scalar cutoff, applied twice, is the jet lift of its square. -/
theorem stripFibreJetField_windowFrame_sq (out : Bool) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (q : Point)
    (j : V × V × V) :
    stripFibreJetField (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V)) q
        (stripFibreJetField (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j) =
      stripFibreJetField (windowFrame out (fun s ↦ χ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j := by
  rw [stripFibreJetField_comp _ _ (differentiable_windowFrame_id out hχ q)
      (differentiable_windowFrame_id out hχ q),
    show (fun r ↦ (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V) r).comp
        (windowFrame out χ (fun _ ↦ ContinuousLinearMap.id ℝ V) r)) =
      windowFrame out (fun s ↦ χ s ^ 2) (fun _ ↦ ContinuousLinearMap.id ℝ V) from
      funext (windowFrame_comp_scalar out χ)]

end Generic

/-! ### Positivity of the cap weight ratios -/

section Ratio

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

theorem capStripRatio_pos (i : Fin (n + 1)) {L δ : ℝ} {q : Point} (hq : q ∈ closedStrip) :
    0 < capStripRatio R i (L := L) (δ := δ) q := by
  rw [capStripRatio, (inputCapSobolevData_on_strip R i (L := L) (δ := δ) hq).2]
  positivity

theorem outputCapStripRatio_pos {L δ : ℝ} {q : Point} (hq : q ∈ closedStrip) :
    0 < outputCapStripRatio R (L := L) (δ := δ) q := by
  have h := (outputCapSobolevData_on_strip R (L := L) (δ := δ) (stripReflect_mem_closedStrip hq)).2
  have hpt : ((-(stripReflect q).1, 1 - (stripReflect q).2) : Point) = q := by ext <;> simp
  rw [hpt] at h
  rw [outputCapStripRatio, h]
  positivity

end Ratio

/-! ### The selected centre -/

section Selected

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

include M in
/-- Distinct end images of the polygon are disjoint. -/
theorem endChart_notMem_endImage {k j : Fin (n + 1)} (hjk : j ≠ k) {q : Point}
    (hq : q ∈ endInterior k) : ((Kd).endChart k).toFun q ∉ endImage ((Kd).endChart j) := by
  rw [endImage_eq_image]
  rintro ⟨p, hp, hpq⟩
  have hqH : q ∈ endHalfStrip (decide (k = 0)) := interior_subset hq
  have hpH : p ∈ endHalfStrip (decide (j = 0)) := interior_subset hp
  have h1 : ((Kd).endChart k).toFun q ∈ ((Rh).chart k).toFun '' endHalfStrip (decide (k = 0)) :=
    ⟨q, hqH, ((selectedEndModel M k).end_eq hqH).symm⟩
  have h2 : ((Kd).endChart k).toFun q ∈ ((Rh).chart j).toFun '' endHalfStrip (decide (j = 0)) :=
    ⟨p, hpH, ((selectedEndModel M j).end_eq hpH).symm.trans hpq⟩
  exact (Set.disjoint_left.1 ((Rh).chart_separated hjk)) h2 h1

theorem endChart_mem_endImage {k : Fin (n + 1)} {q : Point} (hq : q ∈ endInterior k) :
    ((Kd).endChart k).toFun q ∈ endImage ((Kd).endChart k) := by
  rw [endImage_eq_image]
  exact ⟨q, hq, rfl⟩

theorem sin_tsupport_Ioi (k : Fin (n + 1)) : tsupport (excisionSin (c.ρ k)) ⊆ Ioi (c.ρ k - 1) :=
  tsupport_excisionSin_subset.trans fun s hs ↦ by
    simp only [mem_Ici] at hs
    simp only [mem_Ioi]
    linarith

theorem start_lt_ρ_sub_one (k : Fin (n + 1)) : (selectedEndModel M k).start < c.ρ k - 1 := by
  linarith [c.start_add_four_lt k]

/-- **`a₁₄ ∘ b₄₁` on strip `k`**: the jet lift of `sin² θ(dep_k)`. -/
theorem stripA₁₄_stripB₄₁_ae (w : stripSourceSpace M) (k : Fin (n + 1)) :
    ((stripA₁₄ M c (stripB₄₁ M c w) k).val : Point → Jet) =ᵐ[μ] fun q ↦
      stripFibreJetField (windowFrame (decide (k = 0)) (fun s ↦ excisionSin (c.ρ k) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) q ((w k).val q) := by
  set m := selectedEndModel M k
  set out := decide (k = 0)
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have h2 := ae_endInterior_of_ae (Kd) hS hC k (stripB₄₁_ae M c w)
  filter_upwards [stripA₁₄_ae M c (stripB₄₁ M c w) k, h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  have hsC := (tailFrame_spec m (polySinCutoff M c k) m.C m.C_smooth (endFrame_bound_C m)).1
  have hsCi := (tailFrame_spec m (polySinCutoff M c k) m.Ci m.Ci_smooth (endFrame_bound_Ci m)).1
  have hN : closedStrip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  by_cases hI : q ∈ endInterior k
  · rw [indicator_of_mem hI, e2 hI,
      Finset.sum_eq_single k (fun j _ hj ↦ indicator_of_notMem (endChart_notMem_endImage M hj hI) _)
        (fun h ↦ (h (Finset.mem_univ k)).elim),
      indicator_of_mem (endChart_mem_endImage hI), chartCoordinate_endChart m.end_eq hI]
    have hd1 : DifferentiableAt ℝ (windowFrame out (excisionSin (c.ρ k)) m.C) q :=
      (hsC.contDiffAt hN).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (windowFrame out (excisionSin (c.ρ k)) m.Ci) q :=
      (hsCi.contDiffAt hN).differentiableAt (by simp)
    change stripFibreJetField (windowFrame out (excisionSin (c.ρ k)) m.C) q
      (stripFibreJetField (windowFrame out (excisionSin (c.ρ k)) m.Ci) q ((w k).val q)) = _
    rw [stripFibreJetField_comp _ _ hd1 hd2,
      stripFibreJetField_congr (windowFrame_comp_sq out (start_lt_ρ_sub_one M c k) (sin_tsupport_Ioi M c k)
        m.C m.Ci (fun r hr w ↦ (m.C_inv r hr w).2) hq)]
  · rw [indicator_of_notMem hI]
    have hdep : signedStripTailLength out q ≤ 0 := by
      by_contra h
      apply hI
      rw [mem_endInterior_iff_signedEndLength, signedEndLength_eq_signedStripTailLength]
      exact ⟨lt_of_not_ge h, hq⟩
    have hnot : signedStripTailLength out q ∉ tsupport (fun s ↦ excisionSin (c.ρ k) s ^ 2) := by
      intro h
      have h' := (tsupport_mul_subset_left (f := excisionSin (c.ρ k)) (g := excisionSin (c.ρ k)))
        (by simpa [sq] using h)
      have := tsupport_excisionSin_subset h'
      simp only [mem_Ici] at this
      linarith [c.four_lt k]
    have h0 := windowFrame_eventually_zero out (fun _ ↦ ContinuousLinearMap.id ℝ Fibre) hnot
    have hz : stripFibreJetField (windowFrame out (fun s ↦ excisionSin (c.ρ k) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) q = 0 := by
      rw [stripFibreJetField_congr h0]
      refine ContinuousLinearMap.ext fun j ↦ ?_
      simp [stripFibreJetField_apply]
    rw [hz]
    rfl

/-- **`a₂₄ ∘ b₄₂` on strip `j.succ`** (input cap `j`): the jet lift of `cos² θ(s)`. -/
theorem stripA₂₄_stripB₄₂_ae_succ (w : stripSourceSpace M) (j : Fin n) :
    ((stripA₂₄ M γ c (stripB₄₂ M γ c w) j.succ).val : Point → Jet) =ᵐ[μ] fun q ↦
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos (c.ρ j.succ) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) q ((w j.succ).val q) := by
  have h2 := ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
    (inputCapBase (G := G) (φ := φ) X d₀) (capWriteIn_ae M γ c j (w j.succ))
  filter_upwards [capReadIn_ae M γ c j (capWriteIn M γ c j (w j.succ)), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change (capReadIn M γ c j (capWriteIn M γ c j (w j.succ))).val q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · rw [e2 hlt, chartCoordinate_strip' (Rh) j.succ hqC, map_smul, smul_smul,
      mul_inv_cancel₀ (capStripRatio_pos (Rh) j.succ hqC).ne', one_smul,
      stripCosFrame_eq_windowFrame, stripFibreJetField_windowFrame_sq false (contDiff_excisionCos _)]
  · have hge : c.ρ j.succ + 1 < q.1 := by linarith [c.cap j.succ]
    rw [stripFibreJetField_stripCosFrame_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero false (by simpa [signedStripTailLength] using hge)]

/-- **`a₂₄ ∘ b₄₂` on strip `0`** (output cap): the jet lift of `cos² θ(−s)`; the two jet reflections cancel. -/
theorem stripA₂₄_stripB₄₂_ae_zero (w : stripSourceSpace M) :
    ((stripA₂₄ M γ c (stripB₄₂ M γ c w) 0).val : Point → Jet) =ᵐ[μ] fun q ↦
      stripFibreJetField (windowFrame true (fun s ↦ excisionCos (c.ρ 0) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) q ((w 0).val q) := by
  have h2 := ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
    (outputCapBase (G := G) (φ := φ) X d₀ hn) (capWriteOut_ae M γ c (w 0))
  filter_upwards [capReadOut_ae M γ c (capWriteOut M γ c (w 0)), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change (capReadOut M γ c (capWriteOut M γ c (w 0))).val q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : -(L + 1) < q.1
  · rw [e2 hlt, chartCoordinate_strip' (Rh) 0 hqC, map_smul, jetSign_jetSign, map_smul, smul_smul,
      mul_inv_cancel₀ (outputCapStripRatio_pos (Rh) hqC).ne', one_smul,
      stripCosFrameRev_eq_windowFrame, stripFibreJetField_windowFrame_sq true (contDiff_excisionCos _)]
  · have hge : c.ρ 0 + 1 < -q.1 := by linarith [c.cap 0]
    rw [stripFibreJetField_stripCosFrameRev_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero true (by simpa [signedStripTailLength] using hge)]

/-- **`a₂₄ ∘ b₄₂` on strip `k`**: the jet lift of `cos² θ(dep_k)` (both ends together). -/
theorem stripA₂₄_stripB₄₂_ae (w : stripSourceSpace M) (k : Fin (n + 1)) :
    ((stripA₂₄ M γ c (stripB₄₂ M γ c w) k).val : Point → Jet) =ᵐ[μ] fun q ↦
      stripFibreJetField (windowFrame (decide (k = 0)) (fun s ↦ excisionCos (c.ρ k) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) q ((w k).val q) := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h : decide ((0 : Fin (n + 1)) = 0) = true := by simp
    rw [h]
    exact stripA₂₄_stripB₄₂_ae_zero M γ c w
  · have h : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
    rw [h]
    exact stripA₂₄_stripB₄₂_ae_succ M γ c w j

/-- **`one₄`, sources**: `a₁₄ ∘ b₄₁ + a₂₄ ∘ b₄₂ = id` on `X₄` (`sin² θ + cos² θ = 1` on jets). -/
theorem stripOne₄ :
    (stripA₁₄ M c).comp (stripB₄₁ M c) + (stripA₂₄ M γ c).comp (stripB₄₂ M γ c) =
      ContinuousLinearMap.id ℝ (stripSourceSpace M) := by
  refine ContinuousLinearMap.ext fun w ↦ funext fun k ↦ ?_
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (stripA₁₄ M c (stripB₄₁ M c w) k).val
      (stripA₂₄ M γ c (stripB₄₂ M γ c w) k).val, stripA₁₄_stripB₄₁_ae M c w k,
    stripA₂₄_stripB₄₂_ae M γ c w k] with q h0 h1 h2
  change ((stripA₁₄ M c (stripB₄₁ M c w) k).val + (stripA₂₄ M γ c (stripB₄₂ M γ c w) k).val :
    Lp _ 4 _) q = (w k).val q
  rw [h0, Pi.add_apply, h1, h2]
  exact stripFibreJetField_sin_sq_add_cos_sq _ _ _ _

/-! ### Targets -/

/-- **`Q.a₁₄ ∘ Q.b₄₁` on strip `k`**: multiplication by `sin² θ(dep_k)` (`T_k ∘ Ti_k = 1` deep). -/
theorem stripA₁₄Y_stripB₄₁Y_ae (w : stripTargetSpace M) (k : Fin (n + 1)) :
    (stripA₁₄Y M c (stripB₄₁Y M c w) k : Point → Fibre) =ᵐ[μ] fun q ↦
      excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0)) q) ^ 2 • w k q := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have h2 := ae_endInterior_of_ae (Kd) hS hC k (stripB₄₁Y_ae M c w)
  filter_upwards [stripA₁₄Y_ae M c (stripB₄₁Y M c w) k, h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  rw [e1]
  by_cases hI : q ∈ endInterior k
  · rw [indicator_of_mem hI, e2 hI,
      Finset.sum_eq_single k (fun j _ hj ↦ indicator_of_notMem (endChart_notMem_endImage M hj hI) _)
        (fun h ↦ (h (Finset.mem_univ k)).elim),
      indicator_of_mem (endChart_mem_endImage hI),
      chartCoordinate_endChart (selectedEndModel M k).end_eq hI, windowFrame_apply, windowFrame_apply,
      map_smul, smul_smul, ← sq]
    by_cases hd : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q
    · rw [(selectedEndModel M k).T_Ti ⟨hd, Ioo_subset_Icc_self hq⟩]
    · have h0 : excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0)) q) = 0 :=
        excisionSin_of_le (by linarith [start_lt_ρ_sub_one M c k, not_lt.1 hd])
      rw [h0]
      simp
  · rw [indicator_of_notMem hI]
    have hdep : signedStripTailLength (decide (k = 0)) q ≤ 0 := by
      by_contra h
      apply hI
      rw [mem_endInterior_iff_signedEndLength, signedEndLength_eq_signedStripTailLength]
      exact ⟨lt_of_not_ge h, hq⟩
    rw [excisionSin_of_le (by linarith [c.four_lt k])]
    simp

/-- **`Q.a₂₄ ∘ Q.b₄₂` on strip `j.succ`**: multiplication by `cos² θ(s)` (the weight ratios cancel). -/
theorem stripA₂₄Y_stripB₄₂Y_ae_succ (w : stripTargetSpace M) (j : Fin n) :
    (stripA₂₄Y M c (stripB₄₂Y M c w) j.succ : Point → Fibre) =ᵐ[μ] fun q ↦
      excisionCos (c.ρ j.succ) q.1 ^ 2 • w j.succ q := by
  have h2 := ae_strip_of_ae_inputCap (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
    (inputCapBase (G := G) (φ := φ) X d₀) (capWriteInY_ae M c j (w j.succ))
  filter_upwards [capReadInY_ae M c j (capWriteInY M c j (w j.succ)), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change (capReadInY M c j (capWriteInY M c j (w j.succ)) : Point → Fibre) q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · rw [e2 hlt, chartCoordinate_strip' (Rh) j.succ hqC, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [(capStripRatio_pos (Rh) j.succ (L := L) (δ := δ⋆) hqC).ne']
  · have hge : c.ρ j.succ + 1 ≤ q.1 := by linarith [c.cap j.succ]
    rw [excisionCos_of_ge hge]
    simp

/-- **`Q.a₂₄ ∘ Q.b₄₂` on strip `0`**: multiplication by `cos² θ(−s)` (the two signs `−1` cancel). -/
theorem stripA₂₄Y_stripB₄₂Y_ae_zero (w : stripTargetSpace M) :
    (stripA₂₄Y M c (stripB₄₂Y M c w) 0 : Point → Fibre) =ᵐ[μ] fun q ↦
      excisionCos (c.ρ 0) (-q.1) ^ 2 • w 0 q := by
  have h2 := ae_strip_of_ae_outputCap (Rh) (c.cap 0) (c.ρ_nonneg 0)
    (outputCapBase (G := G) (φ := φ) X d₀ hn) (capWriteOutY_ae M c (w 0))
  filter_upwards [capReadOutY_ae M c (capWriteOutY M c (w 0)), h2,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 hq
  change (capReadOutY M c (capWriteOutY M c (w 0)) : Point → Fibre) q = _
  rw [e1]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : -(L + 1) < q.1
  · rw [e2 hlt, chartCoordinate_strip' (Rh) 0 hqC, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
      smul_smul]
    congr 1
    field_simp [(outputCapStripRatio_pos (Rh) (L := L) (δ := δ⋆) hqC).ne']
  · have hge : c.ρ 0 + 1 ≤ -q.1 := by linarith [c.cap 0]
    rw [excisionCos_of_ge hge]
    simp

/-- **`Q.a₂₄ ∘ Q.b₄₂` on strip `k`**: multiplication by `cos² θ(dep_k)`. -/
theorem stripA₂₄Y_stripB₄₂Y_ae (w : stripTargetSpace M) (k : Fin (n + 1)) :
    (stripA₂₄Y M c (stripB₄₂Y M c w) k : Point → Fibre) =ᵐ[μ] fun q ↦
      excisionCos (c.ρ k) (signedStripTailLength (decide (k = 0)) q) ^ 2 • w k q := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h : decide ((0 : Fin (n + 1)) = 0) = true := by simp
    rw [h]
    exact stripA₂₄Y_stripB₄₂Y_ae_zero M c w
  · have h : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
    rw [h]
    exact stripA₂₄Y_stripB₄₂Y_ae_succ M c w j

/-- **`one₄`, targets**: `Q.a₁₄ ∘ Q.b₄₁ + Q.a₂₄ ∘ Q.b₄₂ = id` on `Y₄`. -/
theorem stripOne₄Y :
    (stripA₁₄Y M c).comp (stripB₄₁Y M c) + (stripA₂₄Y M c).comp (stripB₄₂Y M c) =
      ContinuousLinearMap.id ℝ (stripTargetSpace M) := by
  refine ContinuousLinearMap.ext fun w ↦ funext fun k ↦ ?_
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (stripA₁₄Y M c (stripB₄₁Y M c w) k)
      (stripA₂₄Y M c (stripB₄₂Y M c w) k), stripA₁₄Y_stripB₄₁Y_ae M c w k,
    stripA₂₄Y_stripB₄₂Y_ae M c w k] with q h0 h1 h2
  change (stripA₁₄Y M c (stripB₄₁Y M c w) k + stripA₂₄Y M c (stripB₄₂Y M c w) k :
    StripLp (E := Fibre) 4) q = w k q
  rw [h0, Pi.add_apply, h1, h2, ← add_smul, add_comm, excisionCos_sq_add_sin_sq, one_smul]

end Selected

end JainFirst.Unconditional.Polygon.Caps.Excision
