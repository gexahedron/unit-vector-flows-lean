module

public import JainFirst.Native.BlockF2FibreTransport
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.BlockF2FibreTransport

/-! Binary product coordinates on the original weighted trace completion.
Both source maps act on the literal value and both derivative slots. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreTransportL stripFibreTransportL_ae)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "fstL" => ContinuousLinearMap.fst ℝ E F
local notation "sndL" => ContinuousLinearMap.snd ℝ E F
local notation "inlL" => ContinuousLinearMap.inl ℝ E F
local notation "inrL" => ContinuousLinearMap.inr ℝ E F

/-- Literal product of the two boundary trace planes. -/
@[expose] def stripBinaryPlanes
    (P : Bool → ℝ → Submodule ℝ E) (Q : Bool → ℝ → Submodule ℝ F)
    (b : Bool) (s : ℝ) : Submodule ℝ (E × F) := (P b s).prod (Q b s)

section Lp

variable {α : Type} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (ν : Measure α)

/-- Split a product-valued Lp field into its actual two components. -/
def stripBinaryLpSplitL : Lp (E × F) p ν →L[ℝ] (Lp E p ν × Lp F p ν) :=
  ((fstL).compLpL p ν).prod ((sndL).compLpL p ν)

/-- Join the two actual Lp components into a product-valued field. -/
def stripBinaryLpJoinL : (Lp E p ν × Lp F p ν) →L[ℝ] Lp (E × F) p ν :=
  ((inlL).compLpL p ν).coprod ((inrL).compLpL p ν)

theorem stripBinaryLpSplitL_fst_ae (v : Lp (E × F) p ν) :
    (stripBinaryLpSplitL ν v).1 =ᵐ[ν] fun w ↦ (v w).1 :=
  (fstL).coeFn_compLpL v

theorem stripBinaryLpSplitL_snd_ae (v : Lp (E × F) p ν) :
    (stripBinaryLpSplitL ν v).2 =ᵐ[ν] fun w ↦ (v w).2 :=
  (sndL).coeFn_compLpL v

theorem stripBinaryLpJoinL_ae (v : Lp E p ν × Lp F p ν) :
    stripBinaryLpJoinL ν v =ᵐ[ν] fun w ↦ (v.1 w, v.2 w) := by
  let a := (inlL).compLpL p ν v.1
  let b := (inrL).compLpL p ν v.2
  change (a + b : Lp (E × F) p ν) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_add a b, (inlL).coeFn_compLpL v.1, (inrL).coeFn_compLpL v.2]
    with w hw ha hb
  rw [hw, Pi.add_apply, ha, hb]
  change ((v.1 w, (0 : F)) + ((0 : E), v.2 w)) = _
  simp

/-- Split the literal product-valued Lp carrier, including the weighted strip equation target. -/
def stripBinaryLpEquiv : Lp (E × F) p ν ≃L[ℝ] (Lp E p ν × Lp F p ν) :=
  ContinuousLinearEquiv.equivOfInverse (stripBinaryLpSplitL ν) (stripBinaryLpJoinL ν)
    (by
      intro w
      apply Lp.ext
      filter_upwards [stripBinaryLpJoinL_ae ν (stripBinaryLpSplitL ν w),
        stripBinaryLpSplitL_fst_ae ν w, stripBinaryLpSplitL_snd_ae ν w]
        with z h hs ht
      rw [h, hs, ht])
    (by
      intro w
      apply Prod.ext <;> apply Lp.ext
      · filter_upwards [stripBinaryLpSplitL_fst_ae ν (stripBinaryLpJoinL ν w),
          stripBinaryLpJoinL_ae ν w] with z h h'
        rw [h, h']
      · filter_upwards [stripBinaryLpSplitL_snd_ae ν (stripBinaryLpJoinL ν w),
          stripBinaryLpJoinL_ae ν w] with z h h'
        rw [h, h'])

end Lp

variable (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E) (Q : Bool → ℝ → Submodule ℝ F)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "U" => StripW1p δ (stripBinaryPlanes P Q) p
local notation "S" => StripW1p δ P p
local notation "T" => StripW1p δ Q p

private def stripBinaryLeft : U →L[ℝ] S :=
  stripFibreTransportL fstL δ (stripBinaryPlanes P Q) P (fun _ _ _ h ↦ h.1) p

private def stripBinaryRight : U →L[ℝ] T :=
  stripFibreTransportL sndL δ (stripBinaryPlanes P Q) Q (fun _ _ _ h ↦ h.2) p

private def stripBinaryInl : S →L[ℝ] U :=
  stripFibreTransportL inlL δ P (stripBinaryPlanes P Q)
    (fun b s _ h ↦ ⟨h, (Q b s).zero_mem⟩) p

private def stripBinaryInr : T →L[ℝ] U :=
  stripFibreTransportL inrL δ Q (stripBinaryPlanes P Q)
    (fun b s _ h ↦ ⟨(P b s).zero_mem, h⟩) p

private def stripBinaryRead : U →L[ℝ] S × T :=
  (stripBinaryLeft δ P Q p).prod (stripBinaryRight δ P Q p)

private def stripBinaryJoin : S × T →L[ℝ] U :=
  (stripBinaryInl δ P Q p).coprod (stripBinaryInr δ P Q p)

private theorem stripBinaryRead_fst_ae (x : U) :
    (stripBinaryRead δ P Q p x).1.val =ᵐ[μ] fun z ↦
      ((x.val z).1.1, (x.val z).2.1.1, (x.val z).2.2.1) :=
  stripFibreTransportL_ae ..

private theorem stripBinaryRead_snd_ae (x : U) :
    (stripBinaryRead δ P Q p x).2.val =ᵐ[μ] fun z ↦
      ((x.val z).1.2, (x.val z).2.1.2, (x.val z).2.2.2) :=
  stripFibreTransportL_ae ..

private theorem stripBinaryJoin_ae (x : S × T) :
    (stripBinaryJoin δ P Q p x).val =ᵐ[μ] fun z ↦
      (((x.1.val z).1, (x.2.val z).1),
        ((x.1.val z).2.1, (x.2.val z).2.1),
        ((x.1.val z).2.2, (x.2.val z).2.2)) := by
  let a := stripBinaryInl δ P Q p x.1
  let b := stripBinaryInr δ P Q p x.2
  change (a.val + b.val : Lp _ p μ) =ᵐ[μ] _
  have ha : a.val =ᵐ[μ] fun z ↦
      (inlL (x.1.val z).1, inlL (x.1.val z).2.1, inlL (x.1.val z).2.2) :=
    stripFibreTransportL_ae ..
  have hb : b.val =ᵐ[μ] fun z ↦
      (inrL (x.2.val z).1, inrL (x.2.val z).2.1, inrL (x.2.val z).2.2) :=
    stripFibreTransportL_ae ..
  filter_upwards [Lp.coeFn_add a.val b.val, ha, hb] with z h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂]
  simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]

/-- The two factor state spaces are exactly the original completed raw
weighted jets on the product trace planes. -/
def stripBinarySourceEquiv : U ≃L[ℝ] S × T :=
  ContinuousLinearEquiv.equivOfInverse (stripBinaryRead δ P Q p) (stripBinaryJoin δ P Q p)
    (by
      intro x
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [stripBinaryJoin_ae δ P Q p (stripBinaryRead δ P Q p x),
        stripBinaryRead_fst_ae δ P Q p x, stripBinaryRead_snd_ae δ P Q p x]
        with z h h₁ h₂
      rw [h, h₁, h₂])
    (by
      intro x
      apply Prod.ext <;> apply Subtype.ext <;> apply Lp.ext
      · filter_upwards [stripBinaryRead_fst_ae δ P Q p (stripBinaryJoin δ P Q p x),
          stripBinaryJoin_ae δ P Q p x] with z h h'
        rw [h, h']
      · filter_upwards [stripBinaryRead_snd_ae δ P Q p (stripBinaryJoin δ P Q p x),
          stripBinaryJoin_ae δ P Q p x] with z h h'
        rw [h, h'])

theorem stripBinarySourceEquiv_fst_ae (x : U) :
    (stripBinarySourceEquiv δ P Q p x).1.val =ᵐ[μ] fun z ↦
      ((x.val z).1.1, (x.val z).2.1.1, (x.val z).2.2.1) :=
  stripBinaryRead_fst_ae δ P Q p x

theorem stripBinarySourceEquiv_snd_ae (x : U) :
    (stripBinarySourceEquiv δ P Q p x).2.val =ᵐ[μ] fun z ↦
      ((x.val z).1.2, (x.val z).2.1.2, (x.val z).2.2.2) :=
  stripBinaryRead_snd_ae δ P Q p x

/-- A pointwise block diagonal symbol on the original raw jets gives
the two actual factor operators on their completed weighted domains. -/
theorem stripBinaryJetOperator_components
    (A : Lp (((E × F) × (E × F) × (E × F)) →L[ℝ] E × F) ∞ μ)
    (B : Lp ((E × E × E) →L[ℝ] E) ∞ μ)
    (D : Lp ((F × F × F) →L[ℝ] F) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : (E × F) × (E × F) × (E × F),
      A z q = (B z (q.1.1, q.2.1.1, q.2.2.1), D z (q.1.2, q.2.1.2, q.2.2.2))) :
    (stripBinaryLpEquiv μ).toContinuousLinearMap.comp (stripJetOperator δ (stripBinaryPlanes P Q) p A) =
      (ContinuousLinearMap.prodMap (stripJetOperator δ P p B)
        (stripJetOperator δ Q p D)).comp (stripBinarySourceEquiv δ P Q p).toContinuousLinearMap := by
  ext1 x
  let L := stripJetOperator δ (stripBinaryPlanes P Q) p A
  let L₁ := stripJetOperator δ P p B
  let L₂ := stripJetOperator δ Q p D
  let x' := stripBinarySourceEquiv δ P Q p x
  change stripBinaryLpEquiv μ (L x) = (L₁ x'.1,L₂ x'.2)
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [stripBinaryLpSplitL_fst_ae μ (L x),
      stripJetOperator_ae δ (stripBinaryPlanes P Q) p A x,
      stripJetOperator_ae δ P p B x'.1, stripBinarySourceEquiv_fst_ae δ P Q p x, hs]
      with z hOut hL h₁ hX hz
    change (stripBinaryLpEquiv μ (L x)).1 z = (L x z).1 at hOut
    change L x z = _ at hL
    change L₁ x'.1 z = _ at h₁
    change x'.1.val z = _ at hX
    rw [hOut,hL,h₁,hX,hz]
  · filter_upwards [stripBinaryLpSplitL_snd_ae μ (L x),
      stripJetOperator_ae δ (stripBinaryPlanes P Q) p A x,
      stripJetOperator_ae δ Q p D x'.2, stripBinarySourceEquiv_snd_ae δ P Q p x, hs]
      with z hOut hL h₂ hX hz
    change (stripBinaryLpEquiv μ (L x)).2 z = (L x z).2 at hOut
    change L x z = _ at hL
    change L₂ x'.2 z = _ at h₂
    change x'.2.val z = _ at hX
    rw [hOut,hL,h₂,hX,hz]

/-- Onto factor operators give onto simultaneously on the original
weighted product completion, with no second choice of weight. -/
theorem stripBinaryJetOperator_surjective
    (A : Lp (((E × F) × (E × F) × (E × F)) →L[ℝ] E × F) ∞ μ)
    (B : Lp ((E × E × E) →L[ℝ] E) ∞ μ)
    (D : Lp ((F × F × F) →L[ℝ] F) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : (E × F) × (E × F) × (E × F),
      A z q = (B z (q.1.1, q.2.1.1, q.2.2.1), D z (q.1.2, q.2.1.2, q.2.2.2)))
    (hB : Surjective (stripJetOperator δ P p B)) (hD : Surjective (stripJetOperator δ Q p D)) :
    Surjective (stripJetOperator δ (stripBinaryPlanes P Q) p A) := by
  intro y
  let t := stripBinaryLpEquiv (E := E) (F := F) (p := p) μ
  let e := stripBinarySourceEquiv δ P Q p
  obtain ⟨x₁,h₁⟩ := hB (t y).1
  obtain ⟨x₂,h₂⟩ := hD (t y).2
  let x := e.symm (x₁,x₂)
  refine ⟨x,t.injective ?_⟩
  have he := DFunLike.congr_fun (stripBinaryJetOperator_components δ P Q p A B D hs) x
  change t (stripJetOperator δ (stripBinaryPlanes P Q) p A x) =
    (ContinuousLinearMap.prodMap (stripJetOperator δ P p B) (stripJetOperator δ Q p D)) (e x) at he
  rw [he, show e x = (x₁,x₂) from e.apply_symm_apply _]
  change ((stripJetOperator δ P p B) x₁, (stripJetOperator δ Q p D) x₂) = t y
  rw [h₁,h₂]

end JainFirst.Native.StripAnalysis

/-- info: 'JainFirst.Native.StripAnalysis.stripBinaryLpEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripBinaryLpEquiv

/-- info: 'JainFirst.Native.StripAnalysis.stripBinarySourceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripBinarySourceEquiv

/-- info: 'JainFirst.Native.StripAnalysis.stripBinaryJetOperator_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripBinaryJetOperator_components

/-- info: 'JainFirst.Native.StripAnalysis.stripBinaryJetOperator_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripBinaryJetOperator_surjective
