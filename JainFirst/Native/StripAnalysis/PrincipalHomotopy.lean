module

public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
public import TauCeti.Analysis.Fredholm.ContinuousFamily
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.StripAnalysis.JetOperator

/-!
# Index preservation for compatible strip principal homotopies

The domain is the same growing weighted raw-jet completion throughout.
The end frames are retained literally, while the compatible principal
coefficient may vary on the compact core. Fredholmness along the path is
constructed from the geometric hypotheses, not assumed separately.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- The bounded jet coefficient acts continuously on the fixed completed
strip domain in the actual operator norm. -/
theorem continuous_stripJetOperator (δ : ℝ) (P : PlaneField)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (stripJetOperator (V := V) δ P p) := by
  unfold stripJetOperator
  exact (Lp.operatorMultiplication (𝕜 := ℝ) (E := V × V × V)
    (F := V) (μ := μStrip) p).continuous.clm_comp continuous_const

variable [FiniteDimensional ℝ V]

/-- An end frame is unchanged when the principal coefficients agree on
its closed-strip region. All its maps, bounds and model are retained. -/
def StripTransverseLocalFrame.congrPrincipal {P : PlaneField}
    {J K : Point → Endomorphism} {κ : ℝ}
    (F : StripTransverseLocalFrame P J κ)
    (h : ∀ z ∈ F.region ∩ Floer.closedStrip, K z = J z) :
    StripTransverseLocalFrame P K κ where
  model := F.model
  region := F.region
  regionOpen := F.regionOpen
  intoModel := F.intoModel
  outOfModel := F.outOfModel
  intoSmooth := F.intoSmooth
  outSmooth := F.outSmooth
  inverse := F.inverse
  principal z hz v := by rw [h z hz]; exact F.principal z hz v
  intoPlanes := F.intoPlanes
  outPlanes := F.outPlanes
  bounded := F.bounded
  jetDecay := F.jetDecay

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A compatible principal homotopy with fixed geometric ends preserves
the actual integer index at a fixed admissible weight and fixed moving
boundary planes. The decaying zeroth-order coefficient may vary as well.
No Fredholm assumption on the homotopy is needed. -/
theorem fredholm_index_stripJetOperator_of_compatible_homotopy
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (ω₀ : SymplecticForm V) (L : Submodule ℝ V) (hL : ω₀.IsLagrangian L)
    (P : PlaneField) (J : X → Point → AlmostComplexStructure V)
    (S : X → Point → Endomorphism) (M : X → Lp Symbol ∞ μStrip)
    (hMcont : Continuous M)
    (hM : ∀ x, ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M x z q = q.2.1 + stripAlmostComplexPrincipal (J x) z q.2.2 + S x z q.1)
    (hJ : ∀ x, ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J x)) Floer.closedStrip)
    (hc : ∀ x z, z ∈ Floer.closedStrip → ω₀.Compatible (J x z))
    (hJb : ∀ x, ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip,
      ‖stripAlmostComplexPrincipal (J x) z‖ ≤ B)
    (hS : ∀ x, ContinuousOn (S x) Floer.openStrip)
    {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∀ x, ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip,
      ‖S x z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (stripAlmostComplexPrincipal (J x₀)) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hfixed : ∀ x z, z ∈ (left.region ∪ right.region) ∩ Floer.closedStrip →
      J x z = J x₀ z)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    ∀ x, (stripJetOperator δ P 4 (M x)).IsFredholm ∧
      (stripJetOperator δ P 4 (M x)).index =
        (stripJetOperator δ P 4 (M x₀)).index := by
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  have hFred (x : X) : (stripJetOperator δ P 4 (M x)).IsFredholm := by
    let left' := left.congrPrincipal (K := stripAlmostComplexPrincipal (J x))
      (fun z hz ↦ congrArg (fun A : AlmostComplexStructure V ↦ A.toLinearMap.toContinuousLinearMap)
        (hfixed x z ⟨Or.inl hz.1, hz.2⟩))
    let right' := right.congrPrincipal (K := stripAlmostComplexPrincipal (J x))
      (fun z hz ↦ congrArg (fun A : AlmostComplexStructure V ↦ A.toLinearMap.toContinuousLinearMap)
        (hfixed x z ⟨Or.inr hz.1, hz.2⟩))
    exact isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight δ hδ c ω₀ L hL P
      (J x) (S x) (hJ x) (hc x) (M x) (hM x) (hJb x) (hS x) hκ (hSd x)
      R hR left' right' hleft hright hCoreInv hLeftInv hRightInv hBoundary
  have hCont : Continuous fun x ↦ stripJetOperator δ P 4 (M x) :=
    (continuous_stripJetOperator δ P 4).comp hMcont
  intro x
  exact ⟨hFred x, hCont.index_eq_of_preconnectedSpace hFred x x₀⟩

end JainFirst.Native.StripAnalysis
