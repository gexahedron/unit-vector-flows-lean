module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.BodyCarrier
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapOutput
public import JainFirst.Native.BlockF2FibreFieldTransport

/-!
# The strip maps of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), for the strip
body `Z` capped by the input cap of `i₁` and the output cap: the strip problem `X₄` is the pair of constant
strips of the two end models, the input one in the coordinates of `R.strip i₁` (planes `ci.planes`), the
output one in the coordinates of the output chart `R.strip 0` (planes `co.planes`); the two charts differ by
the translation `τ = gzShift R` (`strip_zero_eq`).

* `gzA₁₄ : StripW1p δ P 4 →L X₄`, `x ↦ (sin θ_in · x, T₋τ (sin θ_out · x))`, `gzB₄₁` its transpose;
* `gzA₂₄ : X₂ →L X₄` the cap reads `inputCapReadX` / `outputCapReadX` (cut `ρ = 1`), `gzB₄₂` the writes;
* the target maps `gzA₁₄Y`, `gzB₄₁Y`, `gzA₂₄Y`, `gzB₄₂Y`;
* the a.e. formulas in the coordinates of each strip.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply stripFibreFieldTransport
  stripFibreFieldTransport_ae stripConstantPrincipal)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic: translations and scalar frames -/

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℝ}

/-- **The translation of strip targets** `y ↦ shiftWeight δ σ₀ • y ∘ stripShift σ₀` (the target companion
of `translateW`). -/
@[expose] def translateY (hδ : 0 ≤ δ) (σ₀ : ℝ) : StripLp (E := V) 4 →L[ℝ] StripLp (E := V) 4 :=
  (Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := V) hδ σ₀).toLp _)).comp
    (translateLp (E := V) σ₀ 4).toLinearIsometry.toContinuousLinearMap

theorem translateY_ae (hδ : 0 ≤ δ) (σ₀ : ℝ) (y : StripLp (E := V) 4) :
    (translateY hδ σ₀ y : Point → V) =ᵐ[μ] fun q ↦ shiftWeight δ σ₀ q • y (stripShift σ₀ q) := by
  filter_upwards [opMul_ae (memLp_top_shiftWeight (E := V) hδ σ₀) (translateLp σ₀ 4 y),
    translateLp_ae σ₀ 4 y] with q e1 e2
  change (Lp.operatorMultiplication 4 _ (translateLp σ₀ 4 y) : Point → V) q = _
  rw [e1, e2]
  rfl

/-- The jet of a translated frame is the jet at the translated point. -/
theorem stripFibreJetField_comp_shift (A : Point → V →L[ℝ] V) (σ₀ : ℝ) (q : Point) :
    stripFibreJetField (A ∘ stripShift σ₀) q = stripFibreJetField A (stripShift σ₀ q) := by
  have hD : fderiv ℝ (A ∘ stripShift σ₀) q = fderiv ℝ A (stripShift σ₀ q) := by
    rw [stripShift_eq_add]
    exact fderiv_comp_add_right ((σ₀, 0) : ℝ × ℝ)
  refine ContinuousLinearMap.ext fun j ↦ ?_
  rw [stripFibreJetField_apply, stripFibreJetField_apply, hD]
  rfl

/-- **The output sine frame in output coordinates**: `sframe (gzSinOut τ) ∘ stripShift (−τ)` is the reversed
sine frame `q ↦ sin θ(−q.1) • 1`. -/
theorem sframe_gzSinOut_shift (τ : ℝ) :
    sframe (V := V) (gzSinOut τ) ∘ stripShift (-τ) =
      windowFrame true (excisionSin 1) (fun _ ↦ ContinuousLinearMap.id ℝ V) := by
  funext q
  simp only [Function.comp_apply, sframe, windowFrame, gzSinOut, stripShift, signedStripTailLength,
    ↓reduceIte, Bool.false_eq_true]
  congr 2
  ring

theorem sframe_gzSinOut_jet_shift (τ : ℝ) (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe (gzSinOut τ)) (stripShift (-τ) q) j =
      stripFibreJetField (windowFrame true (excisionSin 1) (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j := by
  rw [← stripFibreJetField_comp_shift, sframe_gzSinOut_shift]

theorem sframe_gzSinIn_eq :
    sframe (V := V) gzSinIn = windowFrame false (excisionSin 1) (fun _ ↦ ContinuousLinearMap.id ℝ V) :=
  rfl

/-- `sin² + cos² = 1` on jets, input orientation. -/
theorem sframe_sinIn_sq_add_cos_sq (q : Point) (j : V × V × V) :
    stripFibreJetField (sframe (V := V) (fun s ↦ gzSinIn s ^ 2)) q j +
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos 1 s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q j = j :=
  stripFibreJetField_sin_sq_add_cos_sq false 1 q j

theorem bound_fderiv_excisionSin_comp (τ : ℝ) :
    ∃ K, ∀ s, ‖fderiv ℝ (gzSinOut τ) s‖ ≤ K := by
  obtain ⟨K, -, hK⟩ := exists_bound_fderiv_excision 1
  refine ⟨K, fun s ↦ ?_⟩
  have h1 : HasFDerivAt (fun x : ℝ ↦ -x - τ) (-(ContinuousLinearMap.id ℝ ℝ)) s :=
    ((hasFDerivAt_id s).neg).sub_const τ
  have h2 := ((contDiff_excisionSin 1).differentiable (by simp) (-s - τ)).hasFDerivAt.comp s h1
  change ‖fderiv ℝ (excisionSin 1 ∘ fun x ↦ -x - τ) s‖ ≤ K
  rw [h2.fderiv]
  calc _ ≤ ‖fderiv ℝ (excisionSin 1) (-s - τ)‖ * ‖-(ContinuousLinearMap.id ℝ ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * 1 := mul_le_mul (hK _).2 (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
        (norm_nonneg _) ((norm_nonneg _).trans ((hK 0).2))
    _ = K := mul_one K

theorem memLp_top_sframe_sinIn : MemLp (stripFibreJetField (sframe (V := V) gzSinIn)) ∞ μ := by
  obtain ⟨K, -, hK⟩ := exists_bound_fderiv_excision 1
  exact memLp_top_sframe contDiff_gzSinIn (c₁ := K) (fun s ↦ abs_excisionSin_le_one (ρ := 1) s)
    fun s ↦ (hK s).2

theorem memLp_top_sframe_sinOut (τ : ℝ) :
    MemLp (stripFibreJetField (sframe (V := V) (gzSinOut τ))) ∞ μ := by
  obtain ⟨K, hK⟩ := bound_fderiv_excisionSin_comp τ
  exact memLp_top_sframe (contDiff_gzSinOut τ) (c₁ := K)
    (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _) hK

/-- The scalar multiplication field `q ↦ f q.1 • 1` on strip targets is essentially bounded. -/
theorem memLp_top_sframe_field {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : ∀ s, |f s| ≤ c) :
    MemLp (sframe (V := V) f) ∞ μ := by
  refine memLp_top_of_bound ((hf.comp continuous_fst).smul continuous_const).aestronglyMeasurable c
    (Eventually.of_forall fun q ↦ ?_)
  calc ‖sframe (V := V) f q‖ = ‖f q.1 • ContinuousLinearMap.id ℝ V‖ := rfl
    _ ≤ |f q.1| * 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ ≤ c := by rw [mul_one]; exact hc _

end Generic

/-! ### The strip body ↔ the two strips -/

section Body

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (ci co : StripTransverseModel V) (P : Bool → ℝ → Submodule ℝ V)
  (hPi : ∀ b s, 1 ≤ s → P b s = ci.planes b s)
  (hPo : ∀ b s, s ≤ -1 - gzShift R → P b s = co.planes b s)
  {δ : ℝ} (hδ : 0 ≤ δ)

local notation "τ" => gzShift R

include hPi in
theorem sinIn_maps_in (s : ℝ) : (∀ b, MapsTo (sframe (V := V) gzSinIn (s, if b then 1 else 0))
    (P b s) (ci.planes b s)) ∧ ∀ b, MapsTo (sframe (V := V) gzSinIn (s, if b then 1 else 0))
    (ci.planes b s) (P b s) := by
  by_cases h : s ≤ 1
  · refine ⟨fun b v _ ↦ ?_, fun b v _ ↦ ?_⟩ <;>
    · simp only [sframe_apply, gzSinIn_of_le h, zero_smul, SetLike.mem_coe]
      exact Submodule.zero_mem _
  · have hP : ∀ b, P b s = ci.planes b s := fun b ↦ hPi b s (le_of_not_ge h)
    refine ⟨fun b v hv ↦ ?_, fun b v hv ↦ ?_⟩
    · simp only [sframe_apply, SetLike.mem_coe]
      rw [← hP b]
      exact Submodule.smul_mem _ _ hv
    · simp only [sframe_apply, SetLike.mem_coe]
      rw [hP b]
      exact Submodule.smul_mem _ _ hv

include hPo in
theorem sinOut_maps (s : ℝ) : (∀ b, MapsTo (sframe (V := V) (gzSinOut τ) (s, if b then 1 else 0))
    (P b s) (co.planes b s)) ∧ ∀ b, MapsTo (sframe (V := V) (gzSinOut τ) (s, if b then 1 else 0))
    (co.planes b s) (P b s) := by
  by_cases h : -1 - τ ≤ s
  · refine ⟨fun b v _ ↦ ?_, fun b v _ ↦ ?_⟩ <;>
    · simp only [sframe_apply, gzSinOut_of_ge h, zero_smul, SetLike.mem_coe]
      exact Submodule.zero_mem _
  · have hP : ∀ b, P b s = co.planes b s := fun b ↦ hPo b s (le_of_lt (lt_of_not_ge h))
    refine ⟨fun b v hv ↦ ?_, fun b v hv ↦ ?_⟩
    · simp only [sframe_apply, SetLike.mem_coe]
      rw [← hP b]
      exact Submodule.smul_mem _ _ hv
    · simp only [sframe_apply, SetLike.mem_coe]
      rw [hP b]
      exact Submodule.smul_mem _ _ hv

include hPi in
/-- The body read into the input strip by `sin θ_in`. -/
@[expose] def zInRead : StripW1p δ P 4 →L[ℝ] StripW1p δ ci.planes 4 :=
  stripFibreFieldTransport (sframe gzSinIn) (contDiff_sframe contDiff_gzSinIn).contDiffOn
    memLp_top_sframe_sinIn δ P ci.planes
    (fun s ↦ ⟨(sinIn_maps_in ci P hPi s).1 false, (sinIn_maps_in ci P hPi s).1 true⟩) 4

include hPi in
/-- The input strip written into the body by `sin θ_in`. -/
@[expose] def zInWrite : StripW1p δ ci.planes 4 →L[ℝ] StripW1p δ P 4 :=
  stripFibreFieldTransport (sframe gzSinIn) (contDiff_sframe contDiff_gzSinIn).contDiffOn
    memLp_top_sframe_sinIn δ ci.planes P
    (fun s ↦ ⟨(sinIn_maps_in ci P hPi s).2 false, (sinIn_maps_in ci P hPi s).2 true⟩) 4

include hPo hδ in
/-- The body read into the output strip (output coordinates) by `sin θ_out`. -/
@[expose] def zOutRead : StripW1p δ P 4 →L[ℝ] StripW1p δ co.planes 4 :=
  (translateW (P := co.planes) (P' := co.planes) hδ (-τ) (fun _ _ ↦ rfl)).comp
    (stripFibreFieldTransport (sframe (gzSinOut τ)) (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn
      (memLp_top_sframe_sinOut τ) δ P co.planes
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).1 false, (sinOut_maps R co P hPo s).1 true⟩) 4)

include hPo hδ in
/-- The output strip (output coordinates) written into the body by `sin θ_out`. -/
@[expose] def zOutWrite : StripW1p δ co.planes 4 →L[ℝ] StripW1p δ P 4 :=
  (stripFibreFieldTransport (sframe (gzSinOut τ)) (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn
      (memLp_top_sframe_sinOut τ) δ co.planes P
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).2 false, (sinOut_maps R co P hPo s).2 true⟩) 4).comp
    (translateW (P := co.planes) (P' := co.planes) hδ τ (fun _ _ ↦ rfl))

include hPi in
theorem zInRead_ae (x : StripW1p δ P 4) :
    ((zInRead ci P hPi (δ := δ) x).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      stripFibreJetField (sframe gzSinIn) q (x.val q) :=
  stripFibreFieldTransport_ae _ _ _ _ _ _ _ _ x

include hPi in
theorem zInWrite_ae (w : StripW1p δ ci.planes 4) :
    ((zInWrite ci P hPi (δ := δ) w).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      stripFibreJetField (sframe gzSinIn) q (w.val q) :=
  stripFibreFieldTransport_ae _ _ _ _ _ _ _ _ w

include hPo hδ in
/-- **`a₁₄` on the output strip**, in output coordinates `q₀` (body point `stripShift (−τ) q₀`). -/
theorem zOutRead_ae (x : StripW1p δ P 4) :
    ((zOutRead R co P hPo hδ x).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      shiftWeight δ (-τ) q • stripFibreJetField (windowFrame true (excisionSin 1)
        (fun _ ↦ ContinuousLinearMap.id ℝ V)) q (x.val (stripShift (-τ) q)) := by
  have h1 := stripFibreFieldTransport_ae (sframe (gzSinOut τ))
    (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn (memLp_top_sframe_sinOut τ) δ P co.planes
    (fun s ↦ ⟨(sinOut_maps R co P hPo s).1 false, (sinOut_maps R co P hPo s).1 true⟩) 4 x
  filter_upwards [translateW_ae (P := co.planes) (P' := co.planes) hδ (-τ) (fun _ _ ↦ rfl)
    (stripFibreFieldTransport (sframe (gzSinOut τ)) (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn
      (memLp_top_sframe_sinOut τ) δ P co.planes
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).1 false, (sinOut_maps R co P hPo s).1 true⟩) 4 x),
    ae_stripShift (-τ) h1] with q e1 e2
  change ((translateW (P := co.planes) (P' := co.planes) hδ (-τ) (fun _ _ ↦ rfl)
    (stripFibreFieldTransport (sframe (gzSinOut τ)) (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn
      (memLp_top_sframe_sinOut τ) δ P co.planes
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).1 false, (sinOut_maps R co P hPo s).1 true⟩) 4 x)).val :
    Point → V × V × V) q = _
  rw [e1, e2, sframe_gzSinOut_jet_shift]

include hPo hδ in
/-- **`b₄₁` on the output strip**, at the body point `q` (output point `stripShift τ q`). -/
theorem zOutWrite_ae (w : StripW1p δ co.planes 4) :
    ((zOutWrite R co P hPo hδ w).val : Point → V × V × V) =ᵐ[μ] fun q ↦
      shiftWeight δ τ q • stripFibreJetField (sframe (gzSinOut τ)) q (w.val (stripShift τ q)) := by
  filter_upwards [stripFibreFieldTransport_ae (sframe (gzSinOut τ))
      (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn (memLp_top_sframe_sinOut τ) δ co.planes P
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).2 false, (sinOut_maps R co P hPo s).2 true⟩) 4
      (translateW (P := co.planes) (P' := co.planes) hδ τ (fun _ _ ↦ rfl) w),
    translateW_ae (P := co.planes) (P' := co.planes) hδ τ (fun _ _ ↦ rfl) w] with q e1 e2
  change ((stripFibreFieldTransport (sframe (gzSinOut τ))
      (contDiff_sframe (contDiff_gzSinOut τ)).contDiffOn (memLp_top_sframe_sinOut τ) δ co.planes P
      (fun s ↦ ⟨(sinOut_maps R co P hPo s).2 false, (sinOut_maps R co P hPo s).2 true⟩) 4
      (translateW (P := co.planes) (P' := co.planes) hδ τ (fun _ _ ↦ rfl) w)).val :
    Point → V × V × V) q = _
  rw [e1, e2, map_smul]

/-! ### Targets -/

/-- The body target read into the input strip: `y ↦ sin θ_in · y`. -/
@[expose] def zInReadY : StripLp (E := V) 4 →L[ℝ] StripLp (E := V) 4 :=
  Lp.operatorMultiplication 4 ((memLp_top_sframe_field (V := V) contDiff_gzSinIn.continuous
    (fun s ↦ abs_excisionSin_le_one (ρ := 1) s)).toLp _)

/-- The body target read into the output strip: `y ↦ T₋τ (sin θ_out · y)`. -/
@[expose] def zOutReadY : StripLp (E := V) 4 →L[ℝ] StripLp (E := V) 4 :=
  (translateY hδ (-τ)).comp (Lp.operatorMultiplication 4 ((memLp_top_sframe_field (V := V)
    (contDiff_gzSinOut τ).continuous (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _)).toLp _))

/-- The output strip target written into the body: `y ↦ sin θ_out · T_τ y`. -/
@[expose] def zOutWriteY : StripLp (E := V) 4 →L[ℝ] StripLp (E := V) 4 :=
  (Lp.operatorMultiplication 4 ((memLp_top_sframe_field (V := V)
    (contDiff_gzSinOut τ).continuous (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _)).toLp _)).comp
    (translateY hδ τ)

theorem zInReadY_ae (y : StripLp (E := V) 4) :
    (zInReadY (V := V) y : Point → V) =ᵐ[μ] fun q ↦ gzSinIn q.1 • y q := by
  filter_upwards [opMul_ae (memLp_top_sframe_field (V := V) contDiff_gzSinIn.continuous
    (fun s ↦ abs_excisionSin_le_one (ρ := 1) s)) y] with q e
  rw [zInReadY, e]
  rfl

theorem zOutReadY_ae (y : StripLp (E := V) 4) :
    (zOutReadY R hδ y : Point → V) =ᵐ[μ] fun q ↦
      shiftWeight δ (-τ) q • (gzSinOut τ (stripShift (-τ) q).1 • y (stripShift (-τ) q)) := by
  have h1 := opMul_ae (memLp_top_sframe_field (V := V) (contDiff_gzSinOut τ).continuous
    (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _)) y
  filter_upwards [translateY_ae hδ (-τ) (Lp.operatorMultiplication 4 ((memLp_top_sframe_field (V := V)
    (contDiff_gzSinOut τ).continuous (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _)).toLp _) y),
    ae_stripShift (-τ) h1] with q e1 e2
  exact e1.trans (by rw [e2]; rfl)

theorem zOutWriteY_ae (y : StripLp (E := V) 4) :
    (zOutWriteY R hδ y : Point → V) =ᵐ[μ] fun q ↦
      gzSinOut τ q.1 • (shiftWeight δ τ q • y (stripShift τ q)) := by
  filter_upwards [opMul_ae (memLp_top_sframe_field (V := V) (contDiff_gzSinOut τ).continuous
      (fun _ ↦ abs_excisionSin_le_one (ρ := 1) _)) (translateY hδ τ y), translateY_ae hδ τ y]
    with q e1 e2
  change (Lp.operatorMultiplication 4 _ (translateY hδ τ y) : Point → V) q = _
  rw [e1, e2]
  rfl

end Body

end JainFirst.Unconditional.Polygon.Caps.Degree
