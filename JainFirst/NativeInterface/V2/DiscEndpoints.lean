module

public import JainFirst.NativeInterface.V2.Decorated
public import JainFirst.Floer.DiscPotential
import all JainFirst.Floer.Disc
import all Mathlib.Basic.Real.Basic

/-!
# Single disc evaluation at actual chord endpoints

The accepted operator is the derivative of the actual closed-disc CR section, in its
literal completed bundle coordinates. Two actual automorphism directions fixing the
one boundary mark are sliced out. Evaluation is the derivative of the actual lifted
brane evaluation, and is onto on that operator's kernel only over the specified point.
There is no global evaluation-submersion requirement. If the Maslov-two fibre is empty
(as for an edge of Maslov number four), this condition is correctly vacuous; rejecting
all empty fibres or all zero models unconditionally would therefore be false.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- The compact disc uses its ordinary raw first-jet norm. -/
def compactDiscNorm : SobolevData :=
  ⟨fun _ ↦ 1, fun _ ↦ Complex.I, fun _ ↦ 1, fun _ ↦ 1⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
  (μ : Floer.DiscClass L → ℤ)

/-- Actual marked-disc map/mark topology before taking conformal orbits. -/
instance markedDiscTopology (k : ℕ) (B : Floer.DiscClass L) :
    TopologicalSpace (Floer.MarkedDisc J k B) :=
  .induced (fun u : Floer.MarkedDisc J k B ↦ (u.map.val.closedMap, u.mark.toFun))
    inferInstance

/-- The quotient topology is induced from the actual marked-disc maps. -/
@[no_expose] instance discModuliTopology (k : ℕ) (B : Floer.DiscClass L) :
    TopologicalSpace (Floer.DiscModuli J k B) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (Floer.MarkedDisc.reparametrization (L := L) J k B)))

/-- Endpoint evaluation regularity, with source, CR derivative, automorphisms and
trace evaluation all bound to the actual representative of every native fibre point. -/
@[no_expose] def DiscEndpointAcceptance (p : L) (exponent : ℝ≥0∞)
    [Fact (1 ≤ exponent)] : Prop :=
  brane.support = L ∧ AdmissibleExponent exponent ∧
    ∀ v : Floer.MaslovTwoEvaluationFiber J μ p,
      ∃ u : Floer.MarkedDisc J 1 v.1.val,
        (Quotient.mk _ u : Floer.DiscModuli J 1 v.1.val) = v.2.val ∧
        u.mark 0 = ⟨1, by simp [Floer.discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ E,
      let W := SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
        (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ planes) exponent
      ∃ (U core : Set W) (map : W → ℂ → M)
        (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
        (f : W → Lp E exponent (surfaceMeasure compactDiscNorm Floer.openDisc))
        (slice : W →L[ℝ] ℝ × ℝ) (orbit₀ orbit₁ : W),
        IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
        map 0 = u.map.val.toFun ∧ ContDiffOn ℝ ∞ f U ∧ f 0 = 0 ∧
        TubularChartRealization (I := I) Floer.closedDisc
          (surfaceMeasure compactDiscNorm Floer.openDisc) exponent
          (surfaceJet compactDiscNorm Floer.closedDisc) (ContinuousLinearMap.id ℝ _)
          W.subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core map ∧
        (∀ q ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map q) Floer.closedDisc ∧
          (f q : ℂ → E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
            (fun w ↦ frame q w (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm Complex.I) -
              J (map q w) (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
                ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm 1))))) ∧
        (∀ q ∈ core, ∀ w ∈ Floer.discBoundary, ∀ z,
          frame q w z ∈ planes w ↔ brane.TangentAt (map q w) z) ∧
        (∀ q ∈ core, ∀ (ξ : ℂ → E) (x : W),
          ContDiffOn ℝ ∞ ξ Floer.closedDisc →
          (x.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
            surfaceJet compactDiscNorm Floer.closedDisc ξ →
          ∀ w ∈ Floer.closedDisc, HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ map (q + t • x) w) 0
            ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame q w).symm (ξ w)))) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ q ∈ U, ∀ w ∈ Floer.closedDisc, ∀ z,
          ‖frame q w z‖ ≤ C * ‖tangentSpaceCastModel I (map q w) z‖ ∧
            ‖tangentSpaceCastModel I (map q w) z‖ ≤ C * ‖frame q w z‖) ∧
        (orbit₀.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
          surfaceJet compactDiscNorm Floer.closedDisc
            (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (1 - w ^ 2)))) ∧
        (orbit₁.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
          surfaceJet compactDiscNorm Floer.closedDisc
            (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (Complex.I * (1 - w) ^ 2)))) ∧
        slice orbit₀ = (1, 0) ∧ slice orbit₁ = (0, 1) ∧
        (∃ e : OpenPartialHomeomorph {q : slice.ker // f q.val = 0}
          (Floer.DiscModuli J 1 v.1.val),
          e.source = {q | q.val.val ∈ U} ∧ (Quotient.mk _ u) ∈ e.target ∧
          ∀ q : slice.ker, q.val ∈ U → ∀ hf : f q.val = 0,
            ∃ w : Floer.MarkedDisc J 1 v.1.val,
              w.mark 0 = ⟨1, by simp [Floer.discBoundary]⟩ ∧
              EqOn w.map.val.toFun (map q.val) Floer.closedDisc ∧
              e ⟨q, hf⟩ = Quotient.mk _ w) ∧
        ∃ (y : brane.carrier) (eval : slice.ker → brane.modelSpace),
          brane.embedding y = p.val ∧
          (∀ q : slice.ker, q.val ∈ U → ∃ z : brane.carrier,
            brane.embedding z = map q.val 1 ∧ z ∈ (extChartAt brane.model y).source ∧
            eval q = extChartAt brane.model y z - extChartAt brane.model y y) ∧
          let fixed := fderiv ℝ f 0
          let A : slice.ker →L[ℝ]
              Lp E exponent (surfaceMeasure compactDiscNorm Floer.openDisc) :=
            fixed.comp slice.ker.subtypeL
          let evaluation := fderiv ℝ eval 0
          HasFDerivAt f fixed 0 ∧ HasFDerivAt eval evaluation 0 ∧
          fixed orbit₀ = 0 ∧ fixed orbit₁ = 0 ∧
          fixed.IsFredholm ∧ fixed.index = Module.finrank ℝ brane.modelSpace + 2 ∧
          ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := slice.ker)
            (F := Lp E exponent (surfaceMeasure compactDiscNorm Floer.openDisc)) A ∧
          ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker)
            (F := Lp E exponent (surfaceMeasure compactDiscNorm Floer.openDisc)) A =
              Module.finrank ℝ brane.modelSpace ∧
          Surjective A ∧ ∀ z, ∃ x, A x = 0 ∧ evaluation x = z

end JainFirst.NativeInterface.V2
