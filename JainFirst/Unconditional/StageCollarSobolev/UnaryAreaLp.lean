module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryAreaEquivalence

/-! Exact two-sided isometry of the ambient source section/jet Lp carriers,
under the original physical coordinates and the actual unweighted area. -/

@[expose] public noncomputable section

open Function Set MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "ν" => ((volume : Measure (ℝ × ℝ)).restrict openStrip)
local notation "μ" d:arg δ:arg => (originalUnarySobolevData d δ).measure

/-- Isometric pullback of flat coordinate fields to the native polygon, and
back, with the original area density. Here the domain points are unchanged:
there is no independently selected strip representative. -/
def unaryAreaLpIsometry (d : PolygonDomain 1) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p ν ≃ₗᵢ[ℝ] Lp V p (μ d δ) := by
  let f := unaryRealRead d
  let g := unaryComplexWrite d
  let hf := unaryRealRead_measurePreserving d δ
  let hg := unaryComplexWrite_measurePreserving d δ
  let P := Lp.compMeasurePreservingₗ (E := V) (p := p) ℝ f hf
  let Q := Lp.compMeasurePreservingₗ (E := V) (p := p) ℝ g hg
  have hP (x : Lp V p ν) : P x =ᵐ[μ d δ] x ∘ f :=
    Lp.coeFn_compMeasurePreserving x hf
  have hQ (y : Lp V p (μ d δ)) : Q y =ᵐ[ν] y ∘ g :=
    Lp.coeFn_compMeasurePreserving y hg
  have h1 : LeftInverse Q P := by
    intro x
    apply Lp.ext
    have h := (hg.quasiMeasurePreserving.ae_eq_comp (hP x))
    have hr : ∀ᵐ z ∂ν, z ∈ openStrip :=
      ae_restrict_mem ((isOpen_Ioo.preimage (continuous_snd :
        Continuous (Prod.snd : ℝ × ℝ → ℝ))).measurableSet)
    filter_upwards [hQ (P x),h,hr] with z hq hp hz
    calc
      Q (P x) z = P x (g z) := hq
      _ = x (f (g z)) := hp
      _ = x z := congrArg x (unaryRealRead_unaryComplexWrite d hz)
  have h2 : RightInverse Q P := by
    intro y
    apply Lp.ext
    have h := (hf.quasiMeasurePreserving.ae_eq_comp (hQ y))
    have hr : ∀ᵐ z ∂(μ d δ), z ∈ openDisc := ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hP (Q y),h,hr] with z hp hq hz
    calc
      P (Q y) z = Q y (f z) := hp
      _ = y (g (f z)) := hq
      _ = y z := congrArg y (unaryComplexWrite_unaryRealRead d hz)
  exact ⟨LinearEquiv.ofLinearMap P Q (LinearMap.ext h2) (LinearMap.ext h1),
    fun x ↦ Lp.norm_compMeasurePreserving x hf⟩

theorem unaryAreaLpIsometry_ae (d : PolygonDomain 1) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp V p ν) :
    unaryAreaLpIsometry d δ p v =ᵐ[μ d δ] fun z ↦ v (unaryRealRead d z) :=
  Lp.coeFn_compMeasurePreserving v (unaryRealRead_measurePreserving d δ)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryAreaLpIsometry_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryAreaLpIsometry_ae
