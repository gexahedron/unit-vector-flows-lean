module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCompact
public import JainFirst.Unconditional.Polygon.Caps.CapReflection
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Translations of the weighted strip and weight changes of a polygon datum (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) in the weighted norms (8.15)–(8.18): the
transplant of a cap onto the full strip of its end reads the cap in a strip-like end chart shifted along the
strip, so two elementary changes of coordinates and weights are needed.

* `translateW (hP : ∀ b s, P' b s = P b (s + σ₀))`: the translation `(ξ ↦ ξ (· + σ₀, ·))` of the weighted strip
  completion `StripW1p δ P 4 → StripW1p δ P' 4`; on raw jets it is `x ↦ exp(δ(|s| − |s + σ₀|)) • x (s + σ₀, t)`
  (`translateW_ae`), the factor comparing the weights `e^{δ|s|}` at the two points; `translateLp` on `L⁴`;
  `translateW_translateW`, `translateLp_translateLp` (inverse translations);
* `withWeight S w`: the datum `S` with the weight replaced by `w` (same frame, density and measure), and the
  weight change `weightChange : PolygonW1p S d F 4 → PolygonW1p (withWeight S w) d F 4`, multiplication of the raw
  jet by the bounded scalar `w / S.weight` (`weightedJet (withWeight S w) ξ = (w / S.weight) • weightedJet S ξ`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Translations of the strip -/

/-- The translation `q ↦ (q.1 + σ₀, q.2)` of the plane. -/
@[expose] def stripShift (σ₀ : ℝ) (q : Point) : Point := (q.1 + σ₀, q.2)

theorem stripShift_apply (σ₀ : ℝ) (q : Point) : stripShift σ₀ q = (q.1 + σ₀, q.2) := rfl

theorem stripShift_stripShift (σ₀ : ℝ) (q : Point) : stripShift (-σ₀) (stripShift σ₀ q) = q := by
  simp [stripShift]

theorem stripShift_neg_stripShift (σ₀ : ℝ) (q : Point) : stripShift σ₀ (stripShift (-σ₀) q) = q := by
  simp [stripShift]

theorem stripShift_eq_add (σ₀ : ℝ) : stripShift σ₀ = fun q ↦ q + (σ₀, 0) := by
  funext q
  ext <;> simp [stripShift]

theorem stripShift_preimage_openStrip (σ₀ : ℝ) : stripShift σ₀ ⁻¹' openStrip = openStrip := by
  ext q
  rfl

theorem stripShift_mem_openStrip (σ₀ : ℝ) {q : Point} (hq : q ∈ openStrip) :
    stripShift σ₀ q ∈ openStrip := hq

theorem stripShift_mem_closedStrip (σ₀ : ℝ) {q : Point} (hq : q ∈ closedStrip) :
    stripShift σ₀ q ∈ closedStrip := hq

theorem measurePreserving_stripShift (σ₀ : ℝ) : MeasurePreserving (stripShift σ₀) ν ν := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ x + σ₀) := measurePreserving_add_right volume σ₀
  have hp : MeasurePreserving (Prod.map (fun x : ℝ ↦ x + σ₀) (id : ℝ → ℝ))
      (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.prod (MeasurePreserving.id volume)
  have hf : stripShift σ₀ = Prod.map (fun x : ℝ ↦ x + σ₀) (id : ℝ → ℝ) := by
    funext q
    rfl
  have hm : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have := (hf ▸ hp).restrict_preimage hm
  rwa [stripShift_preimage_openStrip] at this

theorem ae_stripShift (σ₀ : ℝ) {P : Point → Prop} (h : ∀ᵐ q ∂ν, P q) :
    ∀ᵐ q ∂ν, P (stripShift σ₀ q) :=
  (measurePreserving_stripShift σ₀).quasiMeasurePreserving.ae h

theorem contDiff_stripShift (σ₀ : ℝ) : ContDiff ℝ ∞ (stripShift σ₀) := by
  rw [stripShift_eq_add]
  exact contDiff_id.add contDiff_const

/-- The translation homeomorphism. -/
@[expose] def stripShiftHomeomorph (σ₀ : ℝ) : Point ≃ₜ Point where
  toFun := stripShift σ₀
  invFun := stripShift (-σ₀)
  left_inv := stripShift_stripShift σ₀
  right_inv := stripShift_neg_stripShift σ₀
  continuous_toFun := (contDiff_stripShift σ₀).continuous
  continuous_invFun := (contDiff_stripShift (-σ₀)).continuous

/-- The weight factor of a translation: `exp(δ(|s| − |s + σ₀|))`. -/
@[expose] def shiftWeight (δ σ₀ : ℝ) (q : Point) : ℝ := Real.exp (δ * (|q.1| - |q.1 + σ₀|))

theorem continuous_shiftWeight (δ σ₀ : ℝ) : Continuous (shiftWeight δ σ₀) := by
  unfold shiftWeight
  fun_prop

theorem shiftWeight_le {δ : ℝ} (hδ : 0 ≤ δ) (σ₀ : ℝ) (q : Point) :
    shiftWeight δ σ₀ q ≤ Real.exp (δ * |σ₀|) := by
  unfold shiftWeight
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ hδ
  have := abs_sub_abs_le_abs_sub q.1 (q.1 + σ₀)
  rw [show q.1 - (q.1 + σ₀) = -σ₀ by ring, abs_neg] at this
  exact this

theorem shiftWeight_mul (δ σ₀ : ℝ) (q : Point) :
    shiftWeight (δ) (-σ₀) (stripShift σ₀ q) * shiftWeight δ σ₀ q = 1 := by
  unfold shiftWeight stripShift
  rw [← Real.exp_add, show q.1 + σ₀ + -σ₀ = q.1 by ring]
  rw [show δ * (|q.1 + σ₀| - |q.1|) + δ * (|q.1| - |q.1 + σ₀|) = 0 by ring, Real.exp_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem memLp_top_shiftWeight {δ : ℝ} (hδ : 0 ≤ δ) (σ₀ : ℝ) :
    MemLp (fun q ↦ shiftWeight δ σ₀ q • ContinuousLinearMap.id ℝ E) ∞ ν := by
  refine memLp_top_of_bound ((continuous_shiftWeight δ σ₀).smul continuous_const).aestronglyMeasurable
    (Real.exp (δ * |σ₀|)) (Eventually.of_forall fun q ↦ ?_)
  have hpos : 0 < shiftWeight δ σ₀ q := Real.exp_pos _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  exact (mul_le_of_le_one_right hpos.le ContinuousLinearMap.norm_id_le).trans
    (shiftWeight_le hδ σ₀ q)

/-- The translation of strip `Lᵖ` fields. -/
@[expose] def translateLp (σ₀ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp E p ν ≃ₗᵢ[ℝ] Lp E p ν :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_stripShift σ₀)
    (measurePreserving_stripShift (-σ₀))
    (EventuallyEq.of_eq (funext fun q ↦ stripShift_neg_stripShift σ₀ q))

theorem translateLp_ae (σ₀ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp E p ν) :
    translateLp σ₀ p x =ᵐ[ν] fun q ↦ x (stripShift σ₀ q) := by
  unfold translateLp
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

theorem translateLp_translateLp (σ₀ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp E p ν) :
    translateLp (-σ₀) p (translateLp σ₀ p x) = x := by
  apply Lp.ext
  filter_upwards [translateLp_ae (-σ₀) p (translateLp σ₀ p x),
    ae_stripShift (-σ₀) (translateLp_ae σ₀ p x)] with q h1 h2
  rw [h1, h2, stripShift_neg_stripShift]

/-- **The translation of raw strip jets**, `x ↦ shiftWeight δ σ₀ • x ∘ stripShift σ₀`. -/
@[expose] def translateJetLp {δ : ℝ} (hδ : 0 ≤ δ) (σ₀ : ℝ) :
    Lp (E × E × E) 4 ν →L[ℝ] Lp (E × E × E) 4 ν :=
  (Lp.operatorMultiplication 4 ((memLp_top_shiftWeight (E := E × E × E) hδ σ₀).toLp _)).comp
    (translateLp (E := E × E × E) σ₀ 4).toLinearIsometry.toContinuousLinearMap

theorem translateJetLp_ae {δ : ℝ} (hδ : 0 ≤ δ) (σ₀ : ℝ) (x : Lp (E × E × E) 4 ν) :
    translateJetLp hδ σ₀ x =ᵐ[ν] fun q ↦ shiftWeight δ σ₀ q • x (stripShift σ₀ q) := by
  filter_upwards [Lp.operatorMultiplication_ae ((memLp_top_shiftWeight (E := E × E × E) hδ σ₀).toLp _)
      (translateLp σ₀ 4 x), (memLp_top_shiftWeight (E := E × E × E) hδ σ₀).coeFn_toLp,
    translateLp_ae σ₀ 4 x] with q h1 h2 h3
  change (Lp.operatorMultiplication 4 _ (translateLp σ₀ 4 x) : Point → E × E × E) q = _
  rw [h1, h2, h3]
  rfl

theorem stripJet_shift (δ σ₀ : ℝ) (ξ : Point → E) {q : Point} (hq : q ∈ openStrip) :
    stripJet δ (ξ ∘ stripShift σ₀) q = shiftWeight δ σ₀ q • stripJet δ ξ (stripShift σ₀ q) := by
  have hO : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hqc : closedStrip ∈ 𝓝 q := mem_of_superset (hO.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hsq := stripShift_mem_openStrip σ₀ hq
  have hsc : closedStrip ∈ 𝓝 (stripShift σ₀ q) :=
    mem_of_superset (hO.mem_nhds hsq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hD : fderiv ℝ (ξ ∘ stripShift σ₀) q = fderiv ℝ ξ (stripShift σ₀ q) := by
    rw [stripShift_eq_add]
    exact fderiv_comp_add_right (σ₀, 0)
  have hw : Real.exp (δ * |q.1|) =
      shiftWeight δ σ₀ q * Real.exp (δ * |(stripShift σ₀ q).1|) := by
    rw [shiftWeight, stripShift_apply, ← Real.exp_add]
    congr 1
    ring
  unfold stripJet
  simp only [fderivWithin_of_mem_nhds hqc, fderivWithin_of_mem_nhds hsc, hD, hw, mul_smul,
    Function.comp_apply]

variable {δ : ℝ} {P P' : Bool → ℝ → Submodule ℝ E}

theorem translateJetLp_mapsTo_core (hδ : 0 ≤ δ) (σ₀ : ℝ) (hP : ∀ b s, P' b s = P b (s + σ₀)) :
    MapsTo (translateJetLp hδ σ₀) (stripCore δ P 4) (stripCore δ P' 4) := by
  rintro v ⟨ξ, hξ, hK, hξP, hv⟩
  refine ⟨ξ ∘ stripShift σ₀, hξ.comp (contDiff_stripShift σ₀).contDiffOn
    (fun q hq ↦ stripShift_mem_closedStrip σ₀ hq), hK.comp_homeomorph (stripShiftHomeomorph σ₀),
    fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hP]
    exact (hξP (s + σ₀)).1
  · rw [hP]
    exact (hξP (s + σ₀)).2
  · filter_upwards [translateJetLp_ae hδ σ₀ v, ae_stripShift σ₀ hv, ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with q h1 h2 hq
    rw [h1, h2, stripJet_shift δ σ₀ ξ hq]

/-- **The translation of the weighted strip completion** `StripW1p δ P 4 → StripW1p δ P' 4`. -/
@[expose] def translateW (hδ : 0 ≤ δ) (σ₀ : ℝ) (hP : ∀ b s, P' b s = P b (s + σ₀)) :
    StripW1p δ P 4 →L[ℝ] StripW1p δ P' 4 :=
  ((translateJetLp hδ σ₀).comp (StripW1p δ P 4).subtypeL).codRestrict (StripW1p δ P' 4)
    (fun x ↦ PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _
      (translateJetLp_mapsTo_core hδ σ₀ hP) x.property)

theorem translateW_ae (hδ : 0 ≤ δ) (σ₀ : ℝ) (hP : ∀ b s, P' b s = P b (s + σ₀))
    (x : StripW1p δ P 4) :
    ((translateW hδ σ₀ hP x : StripW1p δ P' 4) : Point → E × E × E) =ᵐ[ν]
      fun q ↦ shiftWeight δ σ₀ q • (x : Lp (E × E × E) 4 ν) (stripShift σ₀ q) :=
  translateJetLp_ae hδ σ₀ x.val

theorem translateW_translateW (hδ : 0 ≤ δ) (σ₀ : ℝ) (hP : ∀ b s, P' b s = P b (s + σ₀))
    (hP' : ∀ b s, P b s = P' b (s + -σ₀)) (x : StripW1p δ P 4) :
    translateW hδ (-σ₀) hP' (translateW hδ σ₀ hP x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [translateW_ae hδ (-σ₀) hP' (translateW hδ σ₀ hP x),
    ae_stripShift (-σ₀) (translateW_ae hδ σ₀ hP x)] with q h1 h2
  rw [h1, h2, smul_smul, stripShift_neg_stripShift, mul_comm]
  have := shiftWeight_mul δ (-σ₀) q
  rw [neg_neg] at this
  rw [this, one_smul]

/-! ### Weight change of a polygon datum -/

section Weight

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {d : Domain n}

/-- **The datum `S` with its weight replaced by `w`** (same frame, density and measure). -/
@[expose] def withWeight (S : SobolevData) (w : ℂ → ℝ) : SobolevData where
  first := S.first
  second := S.second
  density := S.density
  weight := w

theorem withWeight_measure (S : SobolevData) (w : ℂ → ℝ) : (withWeight S w).measure = S.measure :=
  rfl

theorem withWeight_valid {S : SobolevData} {w : ℂ → ℝ} (hS : S.Valid d)
    (hw : ContDiffOn ℝ ∞ w d.surface) (hpos : ∀ z ∈ d.surface, 0 < w z) :
    (withWeight S w).Valid d := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := hS
  exact ⟨h1, h2, hw, h4, h5, fun z hz ↦ ⟨hpos z hz, (h6 z hz).2⟩⟩

theorem weightedJet_withWeight (S : SobolevData) (w : ℂ → ℝ) (ξ : ℂ → V) {z : ℂ}
    (hz : S.weight z ≠ 0) :
    weightedJet (withWeight S w) d ξ z = (w z / S.weight z) • weightedJet S d ξ z := by
  unfold weightedJet
  rw [smul_smul, div_mul_cancel₀ _ hz]
  rfl

variable {S : SobolevData} {w : ℂ → ℝ} (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (hm : MemLp (fun z ↦ (w z / S.weight z) • ContinuousLinearMap.id ℝ (V × V × V)) ∞ S.measure)

theorem weightChange_mapsTo_core (hS : S.Valid d) :
    MapsTo (Lp.operatorMultiplication 4 (hm.toLp _)) (polygonCore S d F 4)
      (polygonCore (withWeight S w) d F 4) := by
  rintro x ⟨ξ, hξ, hK, hF, hx⟩
  refine ⟨ξ, hξ, hK, hF, ?_⟩
  filter_upwards [Lp.operatorMultiplication_ae (hm.toLp _) x, hm.coeFn_toLp, hx,
    ae_mem_polygonOpenDisc S] with z h1 h2 h3 hz
  have hpos := (hS.2.2.2.2.2 z (DiscBoundaryExpansion.openDisc_subset_surface d hz)).1
  change (Lp.operatorMultiplication 4 (hm.toLp _) x : ℂ → V × V × V) z = _
  rw [h1, h2, h3, weightedJet_withWeight S w ξ hpos.ne']
  rfl

/-- **The weight change** `PolygonW1p S → PolygonW1p (withWeight S w)`: the same field, its raw jet multiplied
by `w / S.weight`. -/
@[expose] def weightChange (hS : S.Valid d) :
    PolygonW1p S d F 4 →L[ℝ] PolygonW1p (withWeight S w) d F 4 :=
  ((Lp.operatorMultiplication 4 (hm.toLp _)).comp (PolygonW1p S d F 4).subtypeL).codRestrict
    (PolygonW1p (withWeight S w) d F 4)
    (fun x ↦ PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _
      (weightChange_mapsTo_core F hm hS) x.property)

theorem weightChange_ae (hS : S.Valid d) (x : PolygonW1p S d F 4) :
    ((weightChange F hm hS x : PolygonW1p (withWeight S w) d F 4) : ℂ → V × V × V) =ᵐ[S.measure]
      fun z ↦ (w z / S.weight z) • (x : Lp (V × V × V) 4 S.measure) z := by
  filter_upwards [Lp.operatorMultiplication_ae (hm.toLp _) x.val, hm.coeFn_toLp] with z h1 h2
  change (Lp.operatorMultiplication 4 (hm.toLp _) x.val : ℂ → V × V × V) z = _
  rw [h1, h2]
  rfl

end Weight

end JainFirst.Unconditional.Polygon.Caps.Excision
