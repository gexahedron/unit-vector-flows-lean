module

public import JainFirst.Unconditional.OrdinaryPearl.TrineOrdinaryAssembly
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryHilbertFirstIncidence

/-!
# On the ordinary Hilbert ball, a mixed trine factor needs only finiteness and Leibniz

The existing theorem `exists_trineOrdinaryHilbert_firstIncidence` supplies one compatible
smooth Hilbert family through the product structure and one triple of frame models whose
classwise first incidence holds on an entire open parameter ball. With the assembly of
`TrineOrdinaryAssembly`, for every structure in that ball the literal ordinary data give a
mixed trine factor as soon as the unary fibres and retained binary fibres are finite and
the two retained Leibniz identities hold.

This is an intermediate result. Finiteness and the Leibniz identities are not proved here,
and nothing here asserts that a structure in the ball is generic.
-/

public noncomputable section

open Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "JFamily" =>
  ContMDiffAlmostComplexStructureFamily triangleModel TrineProduct 𝓘(ℝ, HilbertParameters)
    HilbertParameters ⊤

/-- **Intermediate result.** One compatible Hilbert family through the product structure and
one frame-model triple such that, at every structure of an open parameter ball, the literal
ordinary data yield a mixed trine factor from finiteness and the two Leibniz identities. -/
theorem exists_hilbertBall_mixedTrineFactor_of_finite_leibniz {qK : Fin 3 → Kˣ}
    (hq : ∑ i, ((qK i : K)⁻¹) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : JFamily, F.freezeSmooth 0 = triangleProductStructure ∧
      (∀ v, trineProductForm.Compatible (F.freezeSmooth v)) ∧
      ∃ t ∈ Ioo 0 ε, ∃ h : OrdinaryMorse.IndependentFrames t, ∃ δ > 0,
        ∀ v ∈ ball (0 : HilbertParameters) δ,
          ∀ (hu : ∀ a, ((ordinaryTrineData (F.freezeSmooth v)
              (OrdinaryMorse.frameModels t h)).unary a).FiniteFibres)
            (hf : (ordinaryTrineData (F.freezeSmooth v)
              (OrdinaryMorse.frameModels t h)).LowBinaryFinite),
            (∀ a, (ordinaryTrineData (F.freezeSmooth v)
              (OrdinaryMorse.frameModels t h)).RetainedMixedBinaryLeibnizAt
                hu hf (localTrineLift qK hq) a 1 1 (by decide)) →
            (∀ a, (ordinaryTrineData (F.freezeSmooth v)
              (OrdinaryMorse.frameModels t h)).RetainedMixedBinaryLeibnizAt
                hu hf (localTrineLift qK hq) a 1 2 (by decide)) →
            Nonempty (MixedTrineFactor qK hq) := by
  obtain ⟨_, _, F, _, _, hF₀, hF, _, t, ht, h, δ, hδ, _, _, hfirst⟩ :=
    OrdinaryUnary.exists_trineOrdinaryHilbert_firstIncidence ε hε
  refine ⟨F, hF₀, hF, t, ht, h, δ, hδ, ?_⟩
  intro v hv hu hf hsq hcube
  exact ⟨ordinaryMixedTrineFactor hq (hF v).tames t h hu hf
    ⟨fun a B ↦ (hfirst a).2.2 v hv B, hsq, hcube⟩ 0⟩

end JainFirst.Unconditional.OrdinaryPearl
