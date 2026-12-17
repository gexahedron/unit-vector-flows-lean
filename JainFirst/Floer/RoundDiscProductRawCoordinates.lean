module

public import JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# Literal product rearrangement of the three native raw disc slots

Value and both Cartesian derivative slots are rearranged coherently.
The maps on Lp are the actual coordinate projections and injections of
the corresponding Bochner functions, with inverse identities a.e.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "fstL" => ContinuousLinearMap.fst ℝ E F
local notation "sndL" => ContinuousLinearMap.snd ℝ E F
local notation "inlL" => ContinuousLinearMap.inl ℝ E F
local notation "inrL" => ContinuousLinearMap.inr ℝ E F
local notation:max "Slots(" X ")" => (X × X × X)

/-- The literal rearrangement of the two product factors in all three
raw slots, in value / first / second order. -/
def roundDiscProductSlotEquiv : Slots(E × F) ≃L[ℝ] (Slots(E) × Slots(F)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((compactDiscRawSlotMap fstL).prod (compactDiscRawSlotMap sndL))
    ((compactDiscRawSlotMap inlL).coprod (compactDiscRawSlotMap inrL))
    (by
      rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
      simp [compactDiscRawSlotMap, ContinuousLinearMap.coprod_apply])
    (by
      rintro ⟨⟨a, c, e⟩, ⟨b, d, f⟩⟩
      simp [compactDiscRawSlotMap, ContinuousLinearMap.coprod_apply])

@[simp] theorem roundDiscProductSlotEquiv_apply (v : Slots(E × F)) :
    roundDiscProductSlotEquiv v = ((compactDiscRawSlotMap fstL) v, (compactDiscRawSlotMap sndL) v) := by
  rfl

@[simp] theorem roundDiscProductSlotEquiv_symm_apply (v : Slots(E) × Slots(F)) :
    roundDiscProductSlotEquiv.symm v =
      (compactDiscRawSlotMap inlL) v.1 + (compactDiscRawSlotMap inrL) v.2 := by
  rfl

section Lp

variable {α : Type} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (ν : Measure α)

/-- Split a product-valued Lp field into its actual two components. -/
def roundDiscProductLpSplitL : Lp (E × F) p ν →L[ℝ] (Lp E p ν × Lp F p ν) :=
  ((fstL).compLpL p ν).prod ((sndL).compLpL p ν)

/-- Join the two actual Lp components into a product-valued field. -/
def roundDiscProductLpJoinL : (Lp E p ν × Lp F p ν) →L[ℝ] Lp (E × F) p ν :=
  ((inlL).compLpL p ν).coprod ((inrL).compLpL p ν)

theorem roundDiscProductLpSplitL_fst_ae (v : Lp (E × F) p ν) :
    (roundDiscProductLpSplitL ν v).1 =ᵐ[ν] fun w ↦ (v w).1 :=
  (fstL).coeFn_compLpL v

theorem roundDiscProductLpSplitL_snd_ae (v : Lp (E × F) p ν) :
    (roundDiscProductLpSplitL ν v).2 =ᵐ[ν] fun w ↦ (v w).2 :=
  (sndL).coeFn_compLpL v

theorem roundDiscProductLpJoinL_ae (v : Lp E p ν × Lp F p ν) :
    roundDiscProductLpJoinL ν v =ᵐ[ν] fun w ↦ (v.1 w, v.2 w) := by
  let a := (inlL).compLpL p ν v.1
  let b := (inrL).compLpL p ν v.2
  change (a + b : Lp (E × F) p ν) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_add a b, (inlL).coeFn_compLpL v.1, (inrL).coeFn_compLpL v.2]
    with w hw ha hb
  rw [hw, Pi.add_apply, ha, hb]
  change ((v.1 w, (0 : F)) + ((0 : E), v.2 w)) = _
  simp

/-- The factorwise Lp target of a product is the same literal Lp carrier,
with equivalent norms, not an independently postulated function space. -/
def roundDiscProductLpEquiv : Lp (E × F) p ν ≃L[ℝ] (Lp E p ν × Lp F p ν) :=
  ContinuousLinearEquiv.equivOfInverse (roundDiscProductLpSplitL ν) (roundDiscProductLpJoinL ν)
    (by
      intro w
      apply Lp.ext
      filter_upwards [roundDiscProductLpJoinL_ae ν (roundDiscProductLpSplitL ν w),
        roundDiscProductLpSplitL_fst_ae ν w, roundDiscProductLpSplitL_snd_ae ν w]
        with z h hs ht
      rw [h, hs, ht])
    (by
      intro w
      apply Prod.ext <;> apply Lp.ext
      · filter_upwards [roundDiscProductLpSplitL_fst_ae ν (roundDiscProductLpJoinL ν w),
          roundDiscProductLpJoinL_ae ν w] with z h h'
        rw [h, h']
      · filter_upwards [roundDiscProductLpSplitL_snd_ae ν (roundDiscProductLpJoinL ν w),
          roundDiscProductLpJoinL_ae ν w] with z h h'
        rw [h, h'])

end Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "Raw(" X ")" => Lp (Slots(X)) p μ

/-- Both projections act on all three original compact disc Lp slots. -/
def roundDiscProductRawSplitL : Raw(E × F) →L[ℝ] (Raw(E) × Raw(F)) :=
  (compactDiscRawSlotMapLp fstL).prod (compactDiscRawSlotMapLp sndL)

/-- Both inclusions act on all three original compact disc Lp slots. -/
def roundDiscProductRawJoinL : (Raw(E) × Raw(F)) →L[ℝ] Raw(E × F) :=
  (compactDiscRawSlotMapLp inlL).coprod (compactDiscRawSlotMapLp inrL)

theorem roundDiscProductRawSplitL_fst_ae (v : Raw(E × F)) :
    (roundDiscProductRawSplitL v).1 =ᵐ[μ] fun w ↦ (roundDiscProductSlotEquiv (v w)).1 :=
  compactDiscRawSlotMapLp_ae fstL v

theorem roundDiscProductRawSplitL_snd_ae (v : Raw(E × F)) :
    (roundDiscProductRawSplitL v).2 =ᵐ[μ] fun w ↦ (roundDiscProductSlotEquiv (v w)).2 :=
  compactDiscRawSlotMapLp_ae sndL v

theorem roundDiscProductRawJoinL_ae (v : Raw(E) × Raw(F)) :
    roundDiscProductRawJoinL v =ᵐ[μ] fun w ↦ roundDiscProductSlotEquiv.symm (v.1 w, v.2 w) := by
  let a := compactDiscRawSlotMapLp inlL v.1
  let b := compactDiscRawSlotMapLp inrL v.2
  change (a + b : Raw(E × F)) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add a b, compactDiscRawSlotMapLp_ae inlL v.1,
    compactDiscRawSlotMapLp_ae inrL v.2] with w hw ha hb
  rw [hw, Pi.add_apply, ha, hb, roundDiscProductSlotEquiv_symm_apply]

/-- The native raw Lp equivalence uses precisely the three-slot
pointwise permutation, in both directions. -/
def roundDiscProductRawEquiv : Raw(E × F) ≃L[ℝ] (Raw(E) × Raw(F)) :=
  ContinuousLinearEquiv.equivOfInverse roundDiscProductRawSplitL roundDiscProductRawJoinL
    (by
      intro v
      apply Lp.ext
      filter_upwards [roundDiscProductRawJoinL_ae (roundDiscProductRawSplitL v),
        roundDiscProductRawSplitL_fst_ae v, roundDiscProductRawSplitL_snd_ae v] with w h hl hr
      rw [h, hl, hr]
      exact roundDiscProductSlotEquiv.symm_apply_apply (v w))
    (by
      intro v
      apply Prod.ext <;> apply Lp.ext
      · filter_upwards [roundDiscProductRawSplitL_fst_ae (roundDiscProductRawJoinL v),
          roundDiscProductRawJoinL_ae v] with w h h'
        rw [h, h', roundDiscProductSlotEquiv.apply_symm_apply]
      · filter_upwards [roundDiscProductRawSplitL_snd_ae (roundDiscProductRawJoinL v),
          roundDiscProductRawJoinL_ae v] with w h h'
        rw [h, h', roundDiscProductSlotEquiv.apply_symm_apply])

end JainFirst.NativeInterface.V2
