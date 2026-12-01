module

public import JainFirst.Unconditional.Polygon.Caps.CapInstanceFredholm
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import all JainFirst.Native.BlockF2FibreTransport

/-!
# The reflected constant strip operator (support for the output cap, Seidel §11g)

The output cap reads its end in the reflected strip coordinates `(s, t) ↦ (−s, 1 − t)`, so its end
model is `swapModel c` (planes exchanged). The reflection conjugates the constant operator
`∂_s + J ∂_t` with planes `P` to `−(∂_s + J ∂_t)` with planes `(b, s) ↦ P (!b) (−s)` and preserves the
weight `e^{δ|s|}`:

* `measurePreserving_stripReflect`, `reflectLp`: the reflection is an isometry of the strip `Lᵖ`;
* `reflectW`: it maps `StripW1p δ P 4` onto `StripW1p δ P' 4` (jet signs `(a, b, c) ↦ (a, −b, −c)`);
* **`isInvertible_stripConstantPrincipal_reflect`**: invertibility of the constant operator passes to
  the reflected planes, hence (`isInvertible_swapModel`) to the swapped end model at the same weight.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem stripReflect_preimage_openStrip : stripReflect ⁻¹' openStrip = openStrip := by
  ext q
  simp only [mem_preimage, openStrip, mem_Ioo, stripReflect_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem stripReflect_mem_openStrip {q : ℝ × ℝ} (hq : q ∈ openStrip) : stripReflect q ∈ openStrip := by
  rw [← stripReflect_preimage_openStrip] at hq
  exact hq

theorem measurePreserving_stripReflect : MeasurePreserving stripReflect ν ν := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ -x) := Measure.measurePreserving_neg volume
  have h2 : MeasurePreserving (fun x : ℝ ↦ 1 - x) := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hp : MeasurePreserving (Prod.map (fun x : ℝ ↦ -x) (fun x : ℝ ↦ 1 - x))
      (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.prod h2
  have hf : stripReflect = Prod.map (fun x : ℝ ↦ -x) (fun x : ℝ ↦ 1 - x) := by
    funext q
    rfl
  have hm : MeasurableSet (openStrip : Set (ℝ × ℝ)) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have := (hf ▸ hp).restrict_preimage hm
  rwa [stripReflect_preimage_openStrip] at this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reflection of strip `Lᵖ` fields. -/
@[expose] def reflectLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp E p ν ≃ₗᵢ[ℝ] Lp E p ν :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_stripReflect measurePreserving_stripReflect
    (EventuallyEq.of_eq (funext fun q ↦ stripReflect_stripReflect q))

theorem reflectLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp E p ν) :
    reflectLp p x =ᵐ[ν] fun z ↦ x (stripReflect z) := by
  unfold reflectLp
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- A statement a.e. on the strip holds a.e. at the reflected points. -/
theorem ae_reflect {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂ν, P z) : ∀ᵐ z ∂ν, P (stripReflect z) :=
  measurePreserving_stripReflect.quasiMeasurePreserving.ae h

/-- The jet sign `(a, b, c) ↦ (a, −b, −c)`. -/
@[expose] def jetSign : (E × E × E) →L[ℝ] (E × E × E) :=
  (ContinuousLinearMap.fst ℝ E (E × E)).prod
    ((-(ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).prod
      (-(ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))))

theorem jetSign_apply (q : E × E × E) : jetSign q = (q.1, -q.2.1, -q.2.2) := rfl

/-- The reflection of raw strip jets. -/
@[expose] def reflectJetLp : Lp (E × E × E) 4 ν →L[ℝ] Lp (E × E × E) 4 ν :=
  ((jetSign : (E × E × E) →L[ℝ] (E × E × E)).compLpL 4 ν).comp
    (reflectLp (E := E × E × E) 4).toLinearIsometry.toContinuousLinearMap

theorem reflectJetLp_ae (x : Lp (E × E × E) 4 ν) :
    reflectJetLp x =ᵐ[ν] fun z ↦ jetSign (x (stripReflect z)) := by
  filter_upwards [(jetSign : (E × E × E) →L[ℝ] (E × E × E)).coeFn_compLpL (p := 4)
    (reflectLp (E := E × E × E) 4 x), reflectLp_ae 4 x] with z h1 h2
  change ((jetSign : (E × E × E) →L[ℝ] (E × E × E)).compLpL 4 ν (reflectLp 4 x) : ℝ × ℝ → _) z = _
  rw [h1, h2]

/-- The reflected homeomorphism of the plane. -/
@[expose] def stripReflectHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := stripReflect
  invFun := stripReflect
  left_inv := stripReflect_stripReflect
  right_inv := stripReflect_stripReflect
  continuous_toFun := contDiff_stripReflect.continuous
  continuous_invFun := contDiff_stripReflect.continuous

theorem stripJet_reflect (δ : ℝ) {ξ : ℝ × ℝ → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripJet δ (ξ ∘ stripReflect) z = jetSign (stripJet δ ξ (stripReflect z)) := by
  have hzc : closedStrip ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)
  have hrz := stripReflect_mem_openStrip hz
  have hrc : closedStrip ∈ 𝓝 (stripReflect z) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hrz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  have hξd : DifferentiableAt ℝ ξ (stripReflect z) :=
    (hξ.contDiffAt hrc).differentiableAt (by simp)
  have hrd : DifferentiableAt ℝ stripReflect z := contDiff_stripReflect.differentiable (by simp) z
  have hD : ∀ v, fderiv ℝ (ξ ∘ stripReflect) z v = -fderiv ℝ ξ (stripReflect z) v := by
    intro v
    rw [fderiv_comp z hξd hrd, ContinuousLinearMap.comp_apply, fderiv_stripReflect]
    rw [show ((-v.1, -v.2) : ℝ × ℝ) = -v from rfl, map_neg]
  have hw : Real.exp (δ * |(stripReflect z).1|) = Real.exp (δ * |z.1|) := by
    rw [stripReflect_apply, abs_neg]
  unfold stripJet
  simp only [fderivWithin_of_mem_nhds hzc, fderivWithin_of_mem_nhds hrc]
  rw [hD, hD, hw, jetSign_apply]
  simp only [Function.comp_apply, Prod.smul_mk, smul_neg]

variable {δ : ℝ} {P P' : Bool → ℝ → Submodule ℝ E}

theorem reflectJetLp_mapsTo_core (hP : ∀ b s, P' b s = P (!b) (-s)) :
    MapsTo reflectJetLp (stripCore δ P 4) (stripCore δ P' 4) := by
  rintro v ⟨ξ, hξ, hK, hξP, hv⟩
  refine ⟨ξ ∘ stripReflect, hξ.comp contDiff_stripReflect.contDiffOn
    (fun q hq ↦ stripReflect_mem_closedStrip hq), hK.comp_homeomorph stripReflectHomeomorph,
    fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hP]
    have : stripReflect (s, 0) = (-s, 1) := by simp
    simp only [Function.comp_apply, this]
    exact (hξP (-s)).2
  · rw [hP]
    have : stripReflect (s, 1) = (-s, 0) := by simp
    simp only [Function.comp_apply, this]
    exact (hξP (-s)).1
  · filter_upwards [reflectJetLp_ae v, ae_reflect hv, ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h1 h2 hz
    rw [h1, h2, stripJet_reflect δ hξ hz]

/-- **The reflection of the strip completion** `StripW1p δ P 4 → StripW1p δ P' 4`. -/
@[expose] def reflectW (hP : ∀ b s, P' b s = P (!b) (-s)) :
    StripW1p δ P 4 →L[ℝ] StripW1p δ P' 4 :=
  (reflectJetLp.comp (StripW1p δ P 4).subtypeL).codRestrict (StripW1p δ P' 4)
    (fun x ↦ JainFirst.NativeInterface.PolygonBodyLocalization.mapsTo_closedSpan_of_mapsTo_core _
      (reflectJetLp_mapsTo_core hP) x.property)

theorem reflectW_ae (hP : ∀ b s, P' b s = P (!b) (-s)) (x : StripW1p δ P 4) :
    ((reflectW hP x : StripW1p δ P' 4) : ℝ × ℝ → E × E × E) =ᵐ[ν]
      fun z ↦ jetSign ((x : Lp (E × E × E) 4 ν) (stripReflect z)) :=
  reflectJetLp_ae x.val

theorem reflectW_reflectW (hP : ∀ b s, P' b s = P (!b) (-s))
    (hP' : ∀ b s, P b s = P' (!b) (-s)) (x : StripW1p δ P 4) :
    reflectW hP' (reflectW hP x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [reflectW_ae hP' (reflectW hP x), ae_reflect (reflectW_ae hP x)] with z h1 h2
  rw [h1, h2, stripReflect_stripReflect]
  simp [jetSign_apply]

/-- **Invertibility of the constant strip operator passes to the reflected planes.** -/
theorem isInvertible_stripConstantPrincipal_reflect (J : E →L[ℝ] E)
    (hP : ∀ b s, P' b s = P (!b) (-s)) (hP' : ∀ b s, P b s = P' (!b) (-s))
    (hInv : (stripConstantPrincipal J δ P 4).IsInvertible) :
    (stripConstantPrincipal J δ P' 4).IsInvertible := by
  obtain ⟨e, he⟩ := hInv
  let R : StripW1p δ P' 4 ≃L[ℝ] StripW1p δ P 4 :=
    ContinuousLinearEquiv.equivOfInverse (reflectW hP') (reflectW hP)
      (reflectW_reflectW hP' hP) (reflectW_reflectW hP hP')
  let Ny : StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4 :=
    (reflectLp (E := E) 4).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.neg ℝ)
  refine ⟨R.trans (e.trans Ny), ?_⟩
  ext1 x
  apply Lp.ext
  change (Ny (e (R x)) : ℝ × ℝ → E) =ᵐ[ν] (stripConstantPrincipal J δ P' 4 x : ℝ × ℝ → E)
  have he' : ∀ y, e y = stripConstantPrincipal J δ P 4 y := fun y ↦ by rw [← he]; rfl
  have hNy : ∀ y : StripLp (E := E) 4, Ny y = -(reflectLp 4 y) := fun y ↦ rfl
  rw [hNy, he']
  filter_upwards [Lp.coeFn_neg (reflectLp (E := E) 4 (stripConstantPrincipal J δ P 4 (R x))),
    reflectLp_ae 4 (stripConstantPrincipal J δ P 4 (R x)),
    ae_reflect (stripConstantPrincipal_ae J δ P 4 (R x)),
    ae_reflect (reflectW_ae hP' x), stripConstantPrincipal_ae J δ P' 4 x] with z h1 h2 h3 h4 h5
  have h4' : ((R x : StripW1p δ P 4) : Lp (E × E × E) 4 ν) (stripReflect z) =
      jetSign ((x : Lp (E × E × E) 4 ν) (stripReflect (stripReflect z))) := h4
  rw [h1, Pi.neg_apply, h2, h3, h5, h4', stripReflect_stripReflect]
  simp [jetSign_apply]
  abel

/-- **The swapped end model is invertible at the same weight.** -/
theorem isInvertible_swapModel [FiniteDimensional ℝ E] (c : StripTransverseModel E)
    (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) :
    (stripConstantPrincipal (c.principal 0) δ (swapModel c).planes 4).IsInvertible :=
  isInvertible_stripConstantPrincipal_reflect (c.principal 0)
    (fun b s ↦ by cases b <;> rfl) (fun b s ↦ by cases b <;> rfl) hInv

end JainFirst.Unconditional.Polygon.Caps
