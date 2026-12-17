module

public import JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Constant fibre changes on the literal strip completion

A bounded change of fibre coordinates acts on each raw jet slot. It transports
the actual completed boundary-condition domain and the constant principal part.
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

private def fibreJetMap (A : V →L[ℝ] W) : (V × V × V) →L[ℝ] (W × W × W) :=
  (A.comp (ContinuousLinearMap.fst ℝ V (V × V))).prod
    ((A.prodMap A).comp (ContinuousLinearMap.snd ℝ V (V × V)))

private theorem fibreJetMap_apply (A : V →L[ℝ] W) (v : V × V × V) :
    fibreJetMap A v = (A v.1, A v.2.1, A v.2.2) := rfl

private theorem fibreJetMap_stripJet (A : V →L[ℝ] W) (δ : ℝ)
    {ξ : Point → V} (hξ : ContDiffOn ℝ (⊤ : ℕ∞) ξ Floer.closedStrip)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    fibreJetMap A (stripJet δ ξ z) = stripJet δ (A ∘ ξ) z := by
  have hΩ := stripClosed_mem_nhds hz
  have hD : fderiv ℝ (A ∘ ξ) z = A.comp (fderiv ℝ ξ z) :=
    (A.hasFDerivAt.comp z (((hξ z (mem_of_mem_nhds hΩ)).contDiffAt hΩ).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  simp only [stripJet, fderivWithin_of_mem_nhds hΩ, hD, map_smul, fibreJetMap_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]

private theorem fibreJetMap_mem_stripW1p (A : V →L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (fibreJetMap A).compLpL p μStrip x.val ∈ StripW1p δ Q p := by
  let L := (fibreJetMap A).compLpL p μStrip
  let S := (StripW1p δ Q p).comap L.toLinearMap
  have hS : IsClosed (S : Set (Lp (V × V × V) p μStrip)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ (stripCore δ P p) ≤ S := by
    apply Submodule.span_le.2
    intro y hy
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    obtain ⟨ξ, hξ, hc, hb, hjet⟩ := hy
    refine ⟨A ∘ ξ, A.contDiff.comp_contDiffOn hξ, hc.comp_left A.map_zero,
      fun s ↦ ⟨hA false s (hb s).1, hA true s (hb s).2⟩, ?_⟩
    change L y =ᵐ[μStrip] stripJet δ (A ∘ ξ)
    filter_upwards [(fibreJetMap A).coeFn_compLpL y, hjet, stripOpen_ae] with z hL hy hz
    change L y z = _ at hL
    rw [hL, hy, fibreJetMap_stripJet A δ hξ hz]
  exact (Submodule.topologicalClosure_minimal _ hspan hS) x.property

private def stripFibreTransportL (A : V →L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p →L[ℝ] StripW1p δ Q p :=
  (((fibreJetMap A).compLpL p μStrip).comp (StripW1p δ P p).subtypeL).codRestrict _
    (fibreJetMap_mem_stripW1p A δ P Q hA p)

private theorem stripFibreTransportL_ae (A : V →L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (stripFibreTransportL A δ P Q hA p x).val =ᵐ[μStrip] fun z ↦
      (A (x.val z).1, A (x.val z).2.1, A (x.val z).2.2) := by
  filter_upwards [(fibreJetMap A).coeFn_compLpL x.val] with z hz
  exact hz.trans (fibreJetMap_apply A _)

private theorem stripFibreTransportL_inverse (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    stripFibreTransportL A.symm.toContinuousLinearMap δ Q P hB p
      (stripFibreTransportL A.toContinuousLinearMap δ P Q hA p x) = x := by
  apply Subtype.ext
  apply Lp.ext
  let y := stripFibreTransportL A.toContinuousLinearMap δ P Q hA p x
  filter_upwards [stripFibreTransportL_ae A.symm.toContinuousLinearMap δ Q P hB p y,
    stripFibreTransportL_ae A.toContinuousLinearMap δ P Q hA p x] with z h₁ h₂
  change (stripFibreTransportL A.symm.toContinuousLinearMap δ Q P hB p y).val z = _
  change y.val z = _ at h₂
  rw [h₁, h₂]
  simp

/-- An exact fibre equivalence intertwining the boundary planes induces an equivalence
of the two raw weighted Sobolev completions. -/
def stripFibreTransport (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p ≃L[ℝ] StripW1p δ Q p :=
  ContinuousLinearEquiv.equivOfInverse
    (stripFibreTransportL A.toContinuousLinearMap δ P Q hA p)
    (stripFibreTransportL A.symm.toContinuousLinearMap δ Q P hB p)
    (stripFibreTransportL_inverse A δ P Q hA hB p)
    (fun y ↦ by simpa only [ContinuousLinearEquiv.symm_symm] using
      stripFibreTransportL_inverse A.symm δ Q P hB hA p y)

theorem stripFibreTransport_ae (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (stripFibreTransport A δ P Q hA hB p x).val =ᵐ[μStrip] fun z ↦
      (A (x.val z).1, A (x.val z).2.1, A (x.val z).2.2) :=
  stripFibreTransportL_ae A.toContinuousLinearMap δ P Q hA p x

private theorem compLpL_fibreEquiv_inverse (A : V ≃L[ℝ] W) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripLp (E := V) p) : A.symm.toContinuousLinearMap.compLpL p μStrip
      (A.toContinuousLinearMap.compLpL p μStrip x) = x := by
  apply Lp.ext
  filter_upwards [A.symm.toContinuousLinearMap.coeFn_compLpL
    (A.toContinuousLinearMap.compLpL p μStrip x), A.toContinuousLinearMap.coeFn_compLpL x]
    with z h₁ h₂
  rw [h₁, h₂]
  exact A.symm_apply_apply _

/-- The corresponding fibre equivalence of the equation targets. -/
def stripFibreTargetTransport (A : V ≃L[ℝ] W) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p ≃L[ℝ] StripLp (E := W) p :=
  ContinuousLinearEquiv.equivOfInverse (A.toContinuousLinearMap.compLpL p μStrip)
    (A.symm.toContinuousLinearMap.compLpL p μStrip) (compLpL_fibreEquiv_inverse A p)
    (fun x ↦ by simpa only [ContinuousLinearEquiv.symm_symm] using
      compLpL_fibreEquiv_inverse A.symm p x)

private def stripPrincipalJet (J : V →L[ℝ] V) : (V × V × V) →L[ℝ] V :=
  ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
    (J.comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))

/-- The raw constant principal part `∂s + J ∂t` at any weight on the actual carrier. -/
def stripConstantPrincipal (J : V →L[ℝ] V) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p →L[ℝ] StripLp (E := V) p :=
  ((stripPrincipalJet J).compLpL p μStrip).comp (StripW1p δ P p).subtypeL

theorem stripConstantPrincipal_ae (J : V →L[ℝ] V) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    stripConstantPrincipal J δ P p x =ᵐ[μStrip] fun z ↦ (x.val z).2.1 + J (x.val z).2.2 := by
  filter_upwards [(stripPrincipalJet J).coeFn_compLpL x.val] with z hz
  exact hz

/-- A fibre equivalence intertwining the constant structures conjugates their
actual completed strip operators. -/
theorem stripConstantPrincipal_fibreTransport (A : V ≃L[ℝ] W)
    (J : V →L[ℝ] V) (J' : W →L[ℝ] W) (hJ : ∀ v, A (J v) = J' (A v))
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (stripConstantPrincipal J' δ Q p).comp (stripFibreTransport A δ P Q hA hB p).toContinuousLinearMap =
      (stripFibreTargetTransport A p).toContinuousLinearMap.comp (stripConstantPrincipal J δ P p) := by
  ext1 x
  let y := stripFibreTransport A δ P Q hA hB p x
  apply Lp.ext
  filter_upwards [stripConstantPrincipal_ae J' δ Q p y, stripConstantPrincipal_ae J δ P p x,
    stripFibreTransport_ae A δ P Q hA hB p x,
    A.toContinuousLinearMap.coeFn_compLpL (stripConstantPrincipal J δ P p x)] with z h₁ h₂ hy hA'
  change stripConstantPrincipal J' δ Q p y z =
    (A.toContinuousLinearMap.compLpL p μStrip (stripConstantPrincipal J δ P p x)) z
  change y.val z = _ at hy
  rw [h₁, hA', h₂, hy, map_add]
  exact congrArg (A (x.val z).2.1 + ·) (hJ _).symm

end JainFirst.Native.Slice.Block
