module

public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# A variable fibre map on the raw strip completion

The three slots use the pointwise fibre map and the two ordinary product-rule
corrections. This gives a continuous linear map between literal completions
with different moving boundary-plane assignments.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Point := ℝ × ℝ
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The lift of a smooth fibre-map field to the three raw strip jet slots. -/
@[expose] def stripFibreJetField (A : (ℝ × ℝ) → V →L[ℝ] W)
    (z : ℝ × ℝ) : (V × V × V) →L[ℝ] (W × W × W) :=
  let value := ContinuousLinearMap.fst ℝ V (V × V)
  let ds := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let dt := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  ((A z).comp value).prod
    (((A z).comp ds + (fderiv ℝ A z (1, 0)).comp value).prod
      ((A z).comp dt + (fderiv ℝ A z (0, 1)).comp value))

theorem stripFibreJetField_apply (A : (ℝ × ℝ) → V →L[ℝ] W)
    (z : ℝ × ℝ) (v : V × V × V) :
    stripFibreJetField A z v = (A z v.1,
      A z v.2.1 + fderiv ℝ A z (1, 0) v.1, A z v.2.2 + fderiv ℝ A z (0, 1) v.1) := rfl

private theorem stripFibreJetField_stripJet (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (δ : ℝ)
    {ξ : Point → V} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    stripFibreJetField A z (stripJet δ ξ z) =
      stripJet δ (fun w ↦ A w (ξ w)) z := by
  have hn := stripClosed_mem_nhds hz
  have hAd := ((hA z (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt (by simp)
  have hξd := ((hξ z (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt (by simp)
  have hd := (hAd.hasFDerivAt.clm_apply hξd.hasFDerivAt).fderiv
  simp only [stripFibreJetField_apply, stripJet, fderivWithin_of_mem_nhds hn, hd,
    Prod.smul_mk, map_smul, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_add]

private theorem stripFibreField_mem_stripW1p (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hbounded : MemLp (stripFibreJetField A) ∞ μStrip)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    Lp.operatorMultiplication p (hbounded.toLp (stripFibreJetField A)) x.val ∈ StripW1p δ Q p := by
  let a := hbounded.toLp (stripFibreJetField A)
  let L := Lp.operatorMultiplication p a
  let S := (StripW1p δ Q p).comap L.toLinearMap
  have hS : IsClosed (S : Set (Lp (V × V × V) p μStrip)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ (stripCore δ P p) ≤ S := by
    apply Submodule.span_le.2
    intro y hy
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    obtain ⟨ξ, hξ, hc, hb, hjet⟩ := hy
    refine ⟨(fun z ↦ A z (ξ z)), hA.clm_apply hξ, ?_,
      fun s ↦ ⟨(hP s).1 (hb s).1, (hP s).2 (hb s).2⟩, ?_⟩
    · exact hc.of_isClosed_subset isClosed_closure (closure_mono <| by
        intro z hz hz'
        exact hz (by simp only [hz', map_zero]))
    · change L y =ᵐ[μStrip] stripJet δ (fun z ↦ A z (ξ z))
      filter_upwards [Lp.operatorMultiplication_ae a y, hbounded.coeFn_toLp, hjet, stripOpen_ae]
        with z hL ha hy hz
      change L y z = _ at hL
      change a z = _ at ha
      rw [hL, ha, hy, stripFibreJetField_stripJet A hA δ hξ hz]
  exact (Submodule.topologicalClosure_minimal _ hspan hS) x.property

/-- A smooth bounded jet coefficient respecting the boundary planes acts between the
actual weighted `W¹,ᵖ` completions. -/
def stripFibreFieldTransport (A : (ℝ × ℝ) → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hbounded : MemLp (stripFibreJetField A) ∞ μStrip)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ P p →L[ℝ] StripW1p δ Q p :=
  ((Lp.operatorMultiplication p (hbounded.toLp (stripFibreJetField A))).comp
    (StripW1p δ P p).subtypeL).codRestrict _ (stripFibreField_mem_stripW1p A hA hbounded δ P Q hP p)

/-- The map on the completion acts by the exact value and two product-rule slots. -/
theorem stripFibreFieldTransport_ae (A : (ℝ × ℝ) → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hbounded : MemLp (stripFibreJetField A) ∞ μStrip)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (stripFibreFieldTransport A hA hbounded δ P Q hP p x).val =ᵐ[μStrip] fun z ↦
      stripFibreJetField A z (x.val z) := by
  let a := hbounded.toLp (stripFibreJetField A)
  filter_upwards [Lp.operatorMultiplication_ae a x.val, hbounded.coeFn_toLp] with z hz ha
  change Lp.operatorMultiplication p a x.val z = _
  change a z = _ at ha
  rw [hz, ha]

end JainFirst.Native.Slice.Block
