module

public import JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
public import JainFirst.Floer.V4.PairExistence.SpatialStripLinearizationCongr
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Uniqueness and regularity of the actual first-height spatial derivative

All realizations in `TrineSpatialSectionHasIndex` use the same coefficient
functions and agree with the physical background on the closed strip.
Consequently their derivatives are equal. A proof of surjectivity for one
such realization therefore applies to every realization on that same
weighted trace domain.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}

local notation "P" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D
local notation "jet" => trineSpatialResidualJetAt u.map T

/-- The same physical background gives the same completed operator in all
admissible spatial realizations of one strip and transport. -/
theorem trineSpatialLinearization_eq
    (S R : SpatialStripTube I₃ (M := TrineProduct) δ P)
    (b c : Point →ᵇ Jets) (U V : Set Jets) (hU : IsOpen U) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hG' : ContDiffOn ℝ ∞ G (V ×ˢ ball 0 R.radius))
    (hF' : ContDiffOn ℝ ∞ F (V ×ˢ ball 0 R.radius))
    (hb : b ∈ boundedCompositionDomain U)
    (hc : c ∈ boundedCompositionDomain V)
    (hbJet : ∀ z ∈ Floer.closedStrip, b z = jet z)
    (hcJet : ∀ z ∈ Floer.closedStrip, c z = jet z) :
    S.spatialLinearization b U hU G F hG hF =
      R.spatialLinearization c V hV G F hG' hF' := by
  apply SpatialStripTube.spatialLinearization_eq_of_background_ae
    S R b c U V hU hV G F hG hF hG' hF' hb hc
  have hopen : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [ae_restrict_mem hopen] with z hz
  exact (hbJet z (Ioo_subset_Icc_self hz)).trans (hcJet z (Ioo_subset_Icc_self hz)).symm

/-- Surjectivity of the actual spatial derivative. The apparent universal
quantifier only removes the choice of background extension and tube
radius; the following theorem obtains it from one realized derivative. -/
def TrineSpatialRegularity (δ : ℝ) : Prop :=
  ∀ (b : Point →ᵇ Jets) (S : SpatialStripTube I₃ (M := TrineProduct) δ P)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius)),
    (∀ z ∈ Floer.closedStrip, b z = jet z) → b ∈ boundedCompositionDomain U →
      Surjective (S.spatialLinearization b U hU G F hG hF)

/-- One actual surjective derivative is sufficient; no independently
selected regular chart is substituted for the physical operator. -/
theorem trineSpatialRegularity_of_surjective
    (S : SpatialStripTube I₃ (M := TrineProduct) δ P)
    (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hb : b ∈ boundedCompositionDomain U)
    (hbJet : ∀ z ∈ Floer.closedStrip, b z = jet z)
    (hOnto : Surjective (S.spatialLinearization b U hU G F hG hF)) :
    TrineSpatialRegularity u T δ := by
  intro c R V hV hG' hF' hcJet hc
  rw [← trineSpatialLinearization_eq u T S R b c U V hU hV hG hF hG' hF' hb hc hbJet hcJet]
  exact hOnto

/-- The index recorded by the native predicate is unique on its fixed
weighted domain, even if its existential witnesses were constructed by
different analytic arguments. -/
theorem TrineSpatialSectionHasIndex.unique {m n : ℤ}
    (hm : TrineSpatialSectionHasIndex u T δ m)
    (hn : TrineSpatialSectionHasIndex u T δ n) : m = n := by
  obtain ⟨b, S, U, hU, hG, hF, hbJet, hb, _, _, _, _, _, _, hm⟩ := hm
  obtain ⟨c, R, V, hV, hG', hF', hcJet, hc, _, _, _, _, _, _, hn⟩ := hn
  have he := trineSpatialLinearization_eq u T S R b c U V hU hV hG hF hG' hF'
    hb hc hbJet hcJet
  exact hm.symm.trans ((congrArg (fun L ↦ L.index) he).trans hn)

end JainFirst.Pairwise.TrineAmbient
