module

public import JainFirst.Unconditional.Perturbation.LowArity
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.NativeInterface.V2.Coherence
public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized

/-!
# The selected family as the perturbation family of `CoherentRegularityAcceptance` (HRE-5)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j–9k and Remark 9.9: a regular
choice is found inside the class of consistent choices, by Sard–Smale over a Banach space of
deformations. The consumer `polygon-regularity` reaches `JainFirst.Unconditional.Final.Native.NativeAnalysisAt`,
whose last conjunct is `NativeInterface.V2.CoherentRegularityAcceptance` of a smooth perturbation
family through the chosen geometry.

For the literal selected family `selectedGeometry G φ` on `Λ = ℓ¹`, with the selected branes,
weight `δ⋆`, chord flows, pair gaps, harmonic atlas, corner transition and `J₀`:

* `selectedFamily_coherentRegularityAcceptance_iff`: `CoherentRegularityAcceptance … a⋆` holds if
  and only if the set `selectedRegular G φ` of parameters at which every stable polygon moduli
  space is regular is residual and contains `a⋆`. Every other clause (admissible exponent,
  positive weight, pair regularity of all sixteen pairs, coherence and the frozen pair data for
  every parameter, the gap readback, joint smoothness of the one-forms and of the structures in
  parameter, domain point and target) is proved here.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "L" X:max => V2.decoratedLabels G X
local notation "Atlas" => affineNormalizedCenteredAtlas (Option V2.Label)
local notation "Transition" => affineNormalizedCenteredCornerTransition (Option V2.Label)
local notation "J₀" => V4.potentialProductStructure (Dart E)

/-- The selected chord gaps of the sixteen pairs (from their own regular family). -/
def selectedGap (X Y : Label) : HamiltonianChord (Polygon.selectedPair G φ X Y) (L X) (L Y) → ℝ :=
  (selectedPair_regularityAcceptance_unconditional G φ X Y).choose

theorem selectedGap_spec (X Y : Label) :
    PairRegularityAcceptance (Polygon.selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ
      (Polygon.Chart.selectedBranes G φ X) (Polygon.Chart.selectedBranes G φ Y) 4 (Polygon.selectedWeight G φ)
      (chordFlow (Polygon.selectedPair G φ X Y) 0) (selectedGap G φ X Y) :=
  (selectedPair_regularityAcceptance_unconditional G φ X Y).choose_spec

/-- The chord flows of the selected pairs. -/
@[expose] def selectedFlow (X Y : Label) : ℝ → (Dart E → UnitSphere) → (Dart E → UnitSphere) :=
  chordFlow (Polygon.selectedPair G φ X Y) 0

omit [Fintype V] in
/-- Transport of a chord along an equality of pair tables keeps the underlying path. -/
theorem chord_val_eqRec {P P' : Label → Label → StripData (I := sphereProductModel (Dart E))
      (sphereProductForm (Dart E))} (e : P = P') (X Y : Label)
    (x : HamiltonianChord (P X Y) (L X) (L Y)) :
    (e ▸ x : HamiltonianChord (P' X Y) (L X) (L Y)).val = x.val := by
  subst e
  rfl

/-- The gaps of the generators of every member of the family (the seed does not change chords). -/
@[expose] def selectedActualGap (q : Λ) (X Y : Label)
    (x : (Polygon.selectedGeometry G φ q).Generators X Y) : ℝ :=
  selectedGap G φ X Y ((Polygon.selectedGeometry_pairData G φ q) ▸ x :
    HamiltonianChord (Polygon.selectedPair G φ X Y) (L X) (L Y))

/-- The parameters at which every stable polygon moduli space of the selected family is regular
(the regularity clause of `CoherentRegularityAcceptance`, with the selected data). -/
@[expose] def selectedRegular : Set Λ :=
  {q | ∀ n (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (Polygon.selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
    (z : (Polygon.selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))),
      PolygonRegularityAcceptance (Polygon.selectedGeometry G φ q) X x z 4 hn
        (Polygon.Chart.selectedBranes G φ) (Polygon.selectedWeight G φ)
        (Fin.cases (selectedActualGap G φ q _ _ z) (fun i ↦ selectedActualGap G φ q _ _ (x i)))}

/-- **HRE-5.** For the literal selected family, `CoherentRegularityAcceptance` at a parameter `a⋆`
is equivalent to its genericity clause alone: the regular set is residual and contains `a⋆`.
All other clauses are proved: admissible exponent `4`, `0 < δ⋆`, native pair regularity of all
sixteen pairs, frozen pair data and realized coherence on the harmonic atlas for every parameter,
the gap readback, and joint smoothness of the one-forms and of the structures in parameter,
domain point and target. -/
theorem selectedFamily_coherentRegularityAcceptance_iff (chosen : Λ) :
    CoherentRegularityAcceptance (Polygon.selectedGeometry G φ) chosen hσ (Polygon.Chart.selectedBranes G φ) 4
        (Polygon.selectedWeight G φ) (selectedFlow G φ) (Polygon.selectedPair G φ) (selectedGap G φ)
        (selectedActualGap G φ) Atlas Transition (fun _ ↦ J₀) ↔
      selectedRegular G φ ∈ residual Λ ∧ chosen ∈ selectedRegular G φ := by
  obtain ⟨hp, hδ, -⟩ := selectedGap_spec G φ none none
  have hPair : ∀ X Y, PairRegularityAcceptance (Polygon.selectedPair G φ X Y) hσ
      (Polygon.Chart.selectedBranes G φ X) (Polygon.Chart.selectedBranes G φ Y) 4 (Polygon.selectedWeight G φ)
      (selectedFlow G φ X Y) (selectedGap G φ X Y) := selectedGap_spec G φ
  have hCoh : ∀ q, (Polygon.selectedGeometry G φ q).pairData = Polygon.selectedPair G φ ∧
      V2.Coherent (Polygon.selectedGeometry G φ q) Atlas Transition (fun _ ↦ J₀) :=
    fun q ↦ ⟨Polygon.selectedGeometry_pairData G φ q, Polygon.selectedGeometry_realizedCoherent G φ q⟩
  have hGap : ∀ q X Y (x : (Polygon.selectedGeometry G φ q).Generators X Y),
      ∃ y : Chord (Polygon.selectedPair G φ X Y) (L X) (L Y),
        y.val = x.val ∧ selectedActualGap G φ q X Y x = selectedGap G φ X Y y :=
    fun q X Y x ↦ ⟨(Polygon.selectedGeometry_pairData G φ q) ▸ x,
      chord_val_eqRec G (Polygon.selectedGeometry_pairData G φ q) X Y x, rfl⟩
  have hForm : ∀ n (X : Fin (n + 1) → Label) (d : Domain n),
      ContMDiffOn ((𝓘(ℝ, Λ)).prod ((𝓘(ℝ, ℂ)).prod ((𝓘(ℝ, ℂ)).prod (sphereProductModel (Dart E)))))
        𝓘(ℝ) ∞ (fun q ↦ NativeInterface.oneForm ((Polygon.selectedGeometry G φ q.1).polygonData n X d)
          q.2.1 q.2.2.1 q.2.2.2) (univ ×ˢ d.surface ×ˢ univ ×ˢ univ) :=
    fun n X d ↦ blockSeedParameterGeometry_oneForm_smooth (Polygon.selectedSeed E)
      (Polygon.selectedSeed_smooth E) (Polygon.selectedBlockGeometry G φ) X d
  have hStruct : ∀ n (X : Fin (n + 1) → Label) (d : Domain n) (x₀ : Dart E → UnitSphere),
      ContDiffOn ℝ ∞ (fun q : Λ × ℂ × _ ↦ inTangentCoordinates (sphereProductModel (Dart E))
        (sphereProductModel (Dart E)) id id
        (((Polygon.selectedGeometry G φ q.1).polygonData n X d).complexStructure q.2.1).toEndomorphism
          x₀ ((extChartAt (sphereProductModel (Dart E)) x₀).symm q.2.2))
        (univ ×ˢ d.surface ×ˢ (extChartAt (sphereProductModel (Dart E)) x₀).target) :=
    fun n X d x₀ ↦ blockSeedParameterGeometry_structure_smooth (Polygon.selectedSeed E)
      (Polygon.selectedSeed_smooth E) (Polygon.selectedBlockGeometry G φ) X d x₀
  constructor
  · rintro ⟨-, -, -, -, -, -, -, h⟩
    exact h
  · intro h
    exact ⟨hp, hδ, hPair, hCoh, hGap, hForm, hStruct, h⟩

/-- The direction used by the consumer: genericity of `a⋆` gives the full acceptance. -/
theorem selectedFamily_coherentRegularityAcceptance_of_regular {chosen : Λ}
    (hres : selectedRegular G φ ∈ residual Λ) (hchosen : chosen ∈ selectedRegular G φ) :
    CoherentRegularityAcceptance (Polygon.selectedGeometry G φ) chosen hσ (Polygon.Chart.selectedBranes G φ) 4
      (Polygon.selectedWeight G φ) (selectedFlow G φ) (Polygon.selectedPair G φ) (selectedGap G φ)
      (selectedActualGap G φ) Atlas Transition (fun _ ↦ J₀) :=
  (selectedFamily_coherentRegularityAcceptance_iff G φ chosen).mpr ⟨hres, hchosen⟩

end JainFirst.Unconditional.Perturbation
