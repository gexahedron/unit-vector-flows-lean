module

public import JainFirst.PaperFaithful.Pearl2.CliffordMorse
public import JainFirst.PaperFaithful.Pearl2.CliffordMorseProducts
public import JainFirst.PaperFaithful.Pearl2.CliffordMorseGenerators
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
import all JainFirst.PaperFaithful.Pearl2.CliffordMorseGenerators

/-!
# One fixed actual Clifford Morse model in every number of factors

Choose a single actual circle field, independently of the number of factors.
The proved finite-product construction supplies the product field, its exact
coordinatewise flow, Morse--Smale property and zero actual Morse boundary.
The named choices below retain those proved properties. They introduce no
record containing unproved analytic assertions.
-/

public noncomputable section

open Bundle Function Metric Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.CliffordGeometry

set_option backward.isDefEq.respectTransparency false

attribute [local instance] cliffordCircleFinrankFact cliffordCircleCharts
  cliffordCircleManifold

/-- AD08, adaptation. The existing actual circle tangent model, named only
to retain the literal common model in the product-field statements. -/
abbrev CircleModel := EuclideanSpace ℝ (Fin 1)

local instance (n : ℕ) : CompactSpace (CliffordMorseSpace n) :=
  (BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)).compactSpace

local instance (n : ℕ) : T2Space (CliffordMorseSpace n) :=
  (BoundarylessModel.homeomorph (piModel CircleModel (Fin n)) (Fin n → Circle)).t2Space

/-- CE01/CE03/AD08, construction-existence. A fixed actual adapted circle
height field, chosen from its proved existence independently of product size. -/
def circleField (maximum : Circle) (p : Circle) : TangentSpace (𝓡 1) p :=
  Classical.choose (exists_circleHeight_adapted maximum) p

/-- CE03/AD08, adaptation. The fixed actual circle field is adapted by its
proved construction, rather than by a supplied regularity or perfection field. -/
theorem circleField_adapted (maximum : Circle) :
    IsAdaptedPseudoGradient (M := Circle) (sphereHeight maximum) (circleField maximum) :=
  Classical.choose_spec (exists_circleHeight_adapted maximum)

private theorem productExists (maximum : Circle) (n : ℕ) :
    ∃ Y : (p : CliffordMorseSpace n) → TangentSpace 𝓘(ℝ, Fin n → CircleModel) p,
      ∃ hY : IsAdaptedPseudoGradient (cliffordProductHeight maximum n) Y,
        ∃ hsY : hY.IsMorseSmale,
          hsY.morseBoundary (isMorse_cliffordProductHeight maximum n) = 0 ∧
            ∀ t p j, (hY.flow t p : Fin n → Circle) j =
              (circleField_adapted maximum).flow t ((p : Fin n → Circle) j) := by
  let hf := isMorse_sphereHeight (n := 1) maximum
  let hA := circleField_adapted maximum
  obtain ⟨Y, hfY, hY, hsY, hz, hflow⟩ := exists_finProduct_morseBoundary_zero hf hA
    hA.isMorseSmale_sphereHeight (hA.isMorseSmale_sphereHeight.morseBoundary_sphereHeight hf) n
  exact ⟨Y, hY, hsY, hz, hflow⟩

/-- CE01/CE03/AD08, construction-existence. The actual product field is chosen
from the proved construction using the same fixed circle field in every factor. -/
def productField (maximum : Circle) (n : ℕ) (p : CliffordMorseSpace n) :
    TangentSpace 𝓘(ℝ, Fin n → CircleModel) p :=
  Classical.choose (productExists maximum n) p

private theorem productField_spec (maximum : Circle) (n : ℕ) :
    ∃ hY : IsAdaptedPseudoGradient (cliffordProductHeight maximum n) (productField maximum n),
      ∃ hsY : hY.IsMorseSmale,
        hsY.morseBoundary (isMorse_cliffordProductHeight maximum n) = 0 ∧
          ∀ t p j, (hY.flow t p : Fin n → Circle) j =
            (circleField_adapted maximum).flow t ((p : Fin n → Circle) j) :=
  Classical.choose_spec (productExists maximum n)

/-- CE03/AD08, adaptation. The same chosen actual product field is adapted. -/
theorem productField_adapted (maximum : Circle) (n : ℕ) :
    IsAdaptedPseudoGradient (cliffordProductHeight maximum n) (productField maximum n) :=
  Classical.choose (productField_spec maximum n)

/-- CE03/AD08, adaptation. The same chosen actual product field is Morse--Smale. -/
theorem productField_isMorseSmale (maximum : Circle) (n : ℕ) :
    (productField_adapted maximum n).IsMorseSmale :=
  Classical.choose (Classical.choose_spec (productField_spec maximum n))

/-- CE03/AD08, adaptation. Its actual mod-two Morse boundary vanishes in
every number of factors, including the empty product. -/
theorem productField_morseBoundary_zero (maximum : Circle) (n : ℕ) :
    (productField_isMorseSmale maximum n).morseBoundary
      (isMorse_cliffordProductHeight maximum n) = 0 :=
  (Classical.choose_spec (Classical.choose_spec (productField_spec maximum n))).1

/-- CE03/AD08, adaptation. The actual product flow has exactly the fixed
actual circle flow in each coordinate, for all times and all factor counts. -/
theorem productField_flow_apply (maximum : Circle) (n : ℕ) (t : ℝ)
    (p : CliffordMorseSpace n) (j : Fin n) :
    ((productField_adapted maximum n).flow t p : Fin n → Circle) j =
      (circleField_adapted maximum).flow t ((p : Fin n → Circle) j) :=
  (Classical.choose_spec (Classical.choose_spec (productField_spec maximum n))).2 t p j

/-- CE01/CE03/AD08, construction-existence. The same chosen actual product
field is a negative gradient for a proved smooth Riemannian metric. -/
theorem productField_exists_metric (maximum : Circle) (n : ℕ) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → CircleModel) ∞ (Fin n → CircleModel)
        (fun p : CliffordMorseSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → CircleModel) p),
      letI : RiemannianBundle (fun p : CliffordMorseSpace n ↦
        TangentSpace 𝓘(ℝ, Fin n → CircleModel) p) := ⟨g.toRiemannianMetric⟩
      ∀ p, -Manifold.mgradient 𝓘(ℝ, Fin n → CircleModel)
          (cliffordProductHeight maximum n) p = productField maximum n p :=
  IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    (isMorse_cliffordProductHeight maximum n).contMDiff (productField_adapted maximum n)

/-- CE04/AD08, construction-existence. The entire actual pure-flow unary
fibre, running from the output critical point to the input critical point. -/
abbrev PureFlowFibre (maximum : Circle) {n : ℕ} (S T : Finset (Fin n)) :=
  ↥((productField_adapted maximum n).morseTrajectorySlice
    (cliffordMorsePoint maximum T) (cliffordMorsePoint maximum S))

/-- CE04/AD08, adaptation. Every degree-compatible actual pure-flow fibre
is finite by the actual Morse--Smale theorem and the proved integer indices. -/
theorem pureFlowFibre_finite (maximum : Circle) {n : ℕ} (S T : Finset (Fin n))
    (hdim : T.card = S.card + 1) : Finite (PureFlowFibre maximum S T) := by
  let p : criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) :=
    ⟨cliffordMorsePoint maximum T, cliffordMorsePoint_critical maximum T⟩
  let q : criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) :=
    ⟨cliffordMorsePoint maximum S, cliffordMorsePoint_critical maximum S⟩
  have hi : manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel)
      (cliffordProductHeight maximum n) p =
        manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) q + 1 := by
    simpa only [p, q, cliffordMorsePoint_index] using hdim
  exact ((productField_isMorseSmale maximum n).finite_morseTrajectorySlice
    (isMorse_cliffordProductHeight maximum n) hi).to_subtype

/-- AD08, adaptation. The integer cardinality of each actual rigid
pure-flow fibre is even. This follows from the zero actual Morse boundary;
finiteness is proved separately and no infinite-cardinality convention is used. -/
theorem pureFlowFibre_count_zero (maximum : Circle) {n : ℕ} (S T : Finset (Fin n))
    (hdim : T.card = S.card + 1) : (Nat.card (PureFlowFibre maximum S T) : ZMod 2) = 0 := by
  let p : criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) :=
    ⟨cliffordMorsePoint maximum T, cliffordMorsePoint_critical maximum T⟩
  let q : criticalPoints 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) :=
    ⟨cliffordMorsePoint maximum S, cliffordMorsePoint_critical maximum S⟩
  have hi : manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel)
      (cliffordProductHeight maximum n) p =
        manifoldMorseIndex 𝓘(ℝ, Fin n → CircleModel) (cliffordProductHeight maximum n) q + 1 := by
    simpa only [p, q, cliffordMorsePoint_index] using hdim
  have hc := congrArg (fun L ↦ L (Finsupp.single p 1) q)
    (productField_morseBoundary_zero maximum n)
  simp only [IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_single_apply,
    one_mul, LinearMap.zero_apply, Finsupp.zero_apply] at hc
  rw [(productField_isMorseSmale maximum n).morseBoundaryCoeff_eq_ncard
    (isMorse_cliffordProductHeight maximum n) hi] at hc
  simpa only [PureFlowFibre, Nat.card_coe_set_eq] using hc

end JainFirst.PaperFaithful.Pearl2.CliffordGeometry
