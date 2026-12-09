module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.EndChord
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.PairingDegree
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.DegreeVal
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-!
# The degree of a generator is the pairing degree of the transported brane bases (node `cap-degree`, C8)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, (11.39) and §12a: the degree of an intersection point
(here: of an end chord of the selected geometry) is the sign of the ordered symplectic pairing of the oriented brane
tangent spaces at the chord point. The cap operators of node `cap-degree` are set up in the chart `ψ` of Lemma 2 of
C3 (`selectedEndModel_spec`), with the constant form `c.form` of the end model `c`, and with the brane bases transported
by the chart differential (`braneLowerBasis`, `braneUpperBasis`, `Caps/CapOrientation.lean`). The chart differential
`dψ_p` intertwines `J₀` with `c.complexStructure` (`ψ_* J₀ = c.principal 0`), so the transported symplectic form at
the chord point and `c.form` are both tamed by `c.complexStructure`, and the pairing signs agree
(`pairingDet_pos_iff_of_equiv`).

* `roundGraphRelativeChordGeometricDegree_congr` (C0): the geometric degree of a chord depends only on its path;
* **`selectedEnd_pairDegree`** (C8): for nonempty `Dart Eg`, `pairDegree c.form (braneLower) (braneUpper)` is the
  geometric degree of the chosen end chord;
* **`selectedInput_degree_eq`**, **`selectedOutput_degree_eq`**: the degree of the generator `x j` (input end `j.succ`),
  resp. `z` (output end `0`), is the geometric degree of the chosen end chord (CD-1);
* `roundGraphRelativeChordGeometricDegree_of_isEmpty`: for `Dart Eg` empty every degree is `0`.
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "ι" => Fin (Fintype.card Dt)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "σ" => sphereProductForm_isSymplectic Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "XL" i:max => Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i

/-- Two transverse Lagrangian planes span. -/
theorem sup_eq_top_of_lagrangian {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {Ω : SymplecticForm V} {Λ₀ Λ₁ : Submodule ℝ V} (h₀ : Ω.IsLagrangian Λ₀) (h₁ : Ω.IsLagrangian Λ₁)
    (hd : Disjoint Λ₀ Λ₁) : Λ₀ ⊔ Λ₁ = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq Λ₀ Λ₁
  rw [disjoint_iff.mp hd, finrank_bot] at h
  have := h₀.two_mul_finrank
  have := h₁.two_mul_finrank
  omega

set_option maxHeartbeats 1000000 in
/-- **C8: the degree of the chosen end chord is the pairing degree of the transported brane bases for the form of the
end model.** -/
theorem selectedEnd_pairDegree (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) [Nonempty Dt] :
    pairDegree (selectedEndModel M i).c.form
        (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
          (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
          (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.1)
        (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
          (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
          (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.2.1) =
      roundGraphRelativeChordGeometricDegree G φ (XL i) (XU i) (FloerGeometry.stripDataAtEnd (Base) X i)
        (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) := by
  classical
  obtain ⟨hp, hzero, h₀, h₁, hJc, -⟩ := selectedEndChord_spec M i
  let c := (selectedEndModel M i).c
  let g' := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i)
    (FloerGeometry.stripDataAtEnd (Base) X i) (selectedStripDataAtEnd_hamiltonian X i)
    (selectedEndChord M i)
  let Tc := partialChartFrame (selectedEndChart M i) ((selectedEndChord M i).val chordStart) hp
  let T : Fibre ≃ₗ[ℝ] Fibre := Tc.toLinearEquiv
  let LF := roundGraphHeightChordLowerFrame G φ (XL i) (XU i) g'
  let UF := roundGraphHeightChordUpperFrame G φ (XL i) (XU i) g'
  let Ωp := (σ).isNondegenerate.symplecticFormAt (g'.val chordStart)
  have hA : basisFrame (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
      (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i) hp h₀) =
      T.toLinearMap ∘ₗ LF :=
    (chartFrame_comp_lowerFrame G φ _ _ (selectedEndChord M i) (selectedEndChart M i) hp h₀).symm
  have hB : basisFrame (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
      (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i) hp h₁) =
      T.toLinearMap ∘ₗ UF :=
    (chartFrame_comp_upperFrame G φ _ _ (selectedEndChord M i) (selectedEndChart M i) hp h₁).symm
  have hdeg : roundGraphRelativeChordGeometricDegree G φ (XL i) (XU i)
      (FloerGeometry.stripDataAtEnd (Base) X i) (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) =
      orientedIntersectionDegree (symplecticBoundaryPairingMatrix Ωp LF UF).det := by
    unfold roundGraphRelativeChordGeometricDegree roundGraphHeightChordGeometricDegree
    simp only [‹Nonempty Dt›, ↓reduceDIte]
    rfl
  rw [hdeg]
  unfold pairDegree
  rw [hA, hB]
  symm
  apply orientedIntersectionDegree_congr
  have hTame₀ : Ωp.Tames ((J₀).almostComplexStructureAt (g'.val chordStart)) :=
    ((σ).isNondegenerate.tames_iff.mp (hJ).tames) _
  have hTame : c.form.Tames c.complexStructure := ((c.form.compatible_iff _).mp c.compatible).2
  have hT (w : Fibre) : T ((J₀).almostComplexStructureAt (g'.val chordStart) w) = c.complexStructure (T w) := by
    have h := partialChartFrame_structure (J₀) (selectedEndChart M i) hp w
    rw [hzero, hJc] at h
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact h
  have hLo : LinearMap.range (T.toLinearMap ∘ₗ LF) = c.lowerPlane := by
    rw [← hA, range_basisFrame]
  have hUp : LinearMap.range (T.toLinearMap ∘ₗ UF) = c.upperPlane := by
    rw [← hB, range_basisFrame]
  have hiso₀ : ∀ v ∈ LinearMap.range UF, ∀ w ∈ LinearMap.range UF, Ωp v w = 0 := by
    let b := roundGraphHeightChordUpperParam G φ (XL i) (XU i) g'
    let U := roundGraphUntwistedBraneEmbedding G φ (XL i) (XU i) true
    let β := graphBraneChordPositiveBasis G φ (V2.decoration (XU i)) b
    have hBase : U b = g'.val chordStart := roundGraphHeightChordUpperParam_untwisted_image G φ _ _ g'
    have hU := roundGraphUntwistedBraneEmbedding_lagrangian G φ (XL i) (XU i) true
    have hLag := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hU.isLagrangianMap b
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    have h := SymplecticForm.isIsotropic_iff.mp hLag.isIsotropic (UF v) ⟨β.equivFun.symm v, rfl⟩
      (UF w) ⟨β.equivFun.symm w, rfl⟩
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h
    let eval (q : Dt → UnitSphere) (e f : Fibre) := (sphereProductForm Dt).eval₂ q e f
    have hEval : Ωp (UF v) (UF w) = eval (g'.val chordStart) (UF v) (UF w) :=
      (σ).isNondegenerate.symplecticFormAt_apply (g'.val chordStart) (UF v) (UF w)
    exact hEval.trans ((congrArg (fun q ↦ eval q (UF v) (UF w)) hBase).symm.trans h)
  refine pairingDet_pos_iff_of_equiv Ωp _ hTame₀ T c.form c.complexStructure hTame hT LF UF ?_ ?_ hiso₀ ?_
  · rw [← hB]
    exact basisFrame_injective _
  · rw [hLo, hUp]
    exact sup_eq_top_of_lagrangian (V := Fibre) c.lowerLagrangian c.upperLagrangian c.transverse
  · rw [hUp]
    exact SymplecticForm.isIsotropic_iff.mp c.upperLagrangian.isIsotropic

/-- **The degree of the input generator `x j` is the geometric degree of the chosen chord at end `j.succ`** (CD-1). -/
theorem selectedInput_degree_eq (M : SelectedLocalModel G φ a hn X d₀ x z u) (j : Fin n) :
    (selectedGeometry G φ a).degree (X j.castSucc) (X j.succ) (x j) =
      roundGraphRelativeChordGeometricDegree G φ (XL j.succ) (XU j.succ)
        (FloerGeometry.stripDataAtEnd (Base) X j.succ) (selectedStripDataAtEnd_hamiltonian X j.succ)
        (selectedEndChord M j.succ) := by
  have h := selectedEndChord_endPaths M j.succ
  change (x j).val = (selectedEndChord M j.succ).val at h
  rw [selectedGeometry_degree_eq_relative]
  exact roundGraphRelativeChordGeometricDegree_congr G φ _ _ _ _ _ _ h

/-- **The degree of the output generator `z` is the geometric degree of the chosen chord at end `0`** (CD-1). -/
theorem selectedOutput_degree_eq (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z =
      roundGraphRelativeChordGeometricDegree G φ (XL 0) (XU 0)
        (FloerGeometry.stripDataAtEnd (Base) X 0) (selectedStripDataAtEnd_hamiltonian X 0)
        (selectedEndChord M 0) := by
  have h := selectedEndChord_endPaths M 0
  change z.val = (selectedEndChord M 0).val at h
  rw [selectedGeometry_degree_eq_relative]
  exact roundGraphRelativeChordGeometricDegree_congr G φ _ _ _ _ _ _ h

end JainFirst.Unconditional.Polygon.Caps.Degree
