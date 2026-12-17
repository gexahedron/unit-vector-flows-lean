module

public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Pairwise.HamiltonianImageContinuationData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Compact fixed-boundary admissible continuation families

Constructs `CompactContinuationFamily P_minus P_plus` for every ordered pair of strip data on
`Dart E → UnitSphere` over `cylindricalContinuationBetween P_minus P_plus`, proves exact
preservation of shared boundary almost-complex structures at `t = 0` and `t = 1` (via
`SmoothTwoForm.Compatible.cayleyPath_self`), and specializes to all ordinary-stage and
ordinary-to-cylindrical pairs required by action `continuation-data`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Λ" => HilbertParameters

/-! ## Boundary-structure preservation for `cylindricalContinuationBetween` -/

section BoundaryPreservation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- If `P_minus` and `P_plus` share the exact same almost-complex structure `J_fix` at transverse
time `t`, then `cylindricalContinuationBetween P_minus P_plus` retains `J_fix` at time `t` for
every longitudinal coordinate `s : ℝ`. -/
theorem cylindricalContinuationBetween_boundary_eq
    (P_minus P_plus : StripData form) (t : ℝ) (J_fix : SmoothAlmostComplexStructure I M)
    (hM : ∀ x, P_minus.complexStructure.tangentEndomorphism (t, x) = J_fix.toEndomorphism x)
    (hP : ∀ x, P_plus.complexStructure.tangentEndomorphism (t, x) = J_fix.toEndomorphism x)
    (s : ℝ) (x : M) :
    (cylindricalContinuationBetween P_minus P_plus).complexStructure.tangentEndomorphism
      ((s, t), x) = J_fix.toEndomorphism x := by
  have hM_fr : P_minus.complexStructure.freezeSmooth t = J_fix := by
    apply SmoothAlmostComplexStructure.ext
    intro y v
    change (P_minus.complexStructure.freezeSmooth t).toEndomorphism y v = J_fix.toEndomorphism y v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact (P_minus.complexStructure.freeze_apply t y v).trans
      (congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L v) (hM y))
  have hP_fr : P_plus.complexStructure.freezeSmooth t = J_fix := by
    apply SmoothAlmostComplexStructure.ext
    intro y v
    change (P_plus.complexStructure.freezeSmooth t).toEndomorphism y v = J_fix.toEndomorphism y v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact (P_plus.complexStructure.freeze_apply t y v).trans
      (congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L v) (hP y))
  have hJ_comp : form.Compatible J_fix := hM_fr ▸ stripData_freezeSmooth_compatible P_minus t
  change (cylindricalInterpolationStructure P_minus P_plus id (s, t)).toEndomorphism x = _
  unfold cylindricalInterpolationStructure
  rw [(stripData_freezeSmooth_compatible P_minus t).cayleyPath_congr
      (stripData_freezeSmooth_compatible P_plus t).tames hJ_comp hJ_comp.tames hM_fr hP_fr,
    SmoothTwoForm.Compatible.cayleyPath_self]

end BoundaryPreservation

/-! ## Construction on `Dart E → UnitSphere` -/

section CompactSphereProduct

variable {E : Type} [Fintype E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σₛ" => sphereProductForm (Dart E)
local notation "hσₛ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)

/-- Construct a `CompactContinuationFamily` between any two strip data `P_minus` and `P_plus` on
`Dart E → UnitSphere`. -/
theorem exists_compactContinuationFamily (P_minus P_plus : StripData σₛ) :
    Nonempty (CompactContinuationFamily P_minus P_plus) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : IsManifold Iₛ ∞ Mₛ :=
    TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)
  obtain ⟨fam⟩ := exists_admissibleContinuationFamily
    (hω := (hσₛ).isNondegenerate)
    (ι := sphereProductInclusion (Dart E))
    (normalize := sphereProductNormalize (Dart E))
    (U := (sphereProductAmbientOpen (Dart E) : Set (Dart E → Vec3)))
    (hU := (sphereProductAmbientOpen (Dart E)).isOpen)
    (hι := sphereProductInclusion_contMDiff (Dart E))
    (hN := contMDiffOn_sphereProductNormalize (Dart E))
    (hdom := fun x _ ↦ sphereProductInclusion_mem_ambientOpen (Dart E) x)
    (hleft := sphereProductNormalize_inclusion (Dart E))
    (D₀ := cylindricalContinuationBetween P_minus P_plus)
    (P_minus := P_minus) (P_plus := P_plus)
    (hNeg := cylindricalContinuationBetween_exact_negative P_minus P_plus)
    (hPos := cylindricalContinuationBetween_exact_positive P_minus P_plus)
    (O_target := univ) (K_target := univ)
    (hO := isOpen_univ) (hK := isCompact_univ) (hOK := subset_rfl)
    (χ_target := fun _ ↦ 1) (hχT := contMDiff_const)
    (hχT_supp := Function.support_const one_ne_zero)
  refine ⟨⟨fam, ?_, ?_⟩⟩
  · intro J_L hM hP b s x
    rw [fam.sameComplexStructure b]
    exact cylindricalContinuationBetween_boundary_eq P_minus P_plus 0 J_L hM hP s x
  · intro J_U hM hP b s x
    rw [fam.sameComplexStructure b]
    exact cylindricalContinuationBetween_boundary_eq P_minus P_plus 1 J_U hM hP s x

variable {V : Type} [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every ordered pair of members of `OrdinaryStageFamily` (across any height/local parameters and
any stages `s₁, s₂`) admits a `CompactContinuationFamily` retaining the fixed round product
structure `J₀` at both `t = 0` and `t = 1` for every parameter `b` and every longitudinal
coordinate `r : ℝ`. -/
theorem ordinaryStage_compactContinuationFamily
    {a₁ a₂ : Dart E → Vec3} {ε₁ ε₂ : ℝ}
    {F₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {F₂ : TrineAmbient.TrineKleinHilbertHeightFamily ε₂}
    {aL₁ aL₂ : HilbertParameters}
    (P₁ : OrdinaryStageFamily G φ a₁ F₁ aL₁) (P₂ : OrdinaryStageFamily G φ a₂ F₂ aL₂)
    (s₁ s₂ : Finset E) :
    ∃ K : CompactContinuationFamily (P₁.data s₁) (P₂.data s₂),
      ∀ (b : Λ) (r : ℝ) (t : ℝ), (t = 0 ∨ t = 1) → ∀ x : Mₛ,
        (K.family.data b).complexStructure.tangentEndomorphism ((r, t), x) =
          (J₀).toEndomorphism x := by
  obtain ⟨K⟩ := exists_compactContinuationFamily (P₁.data s₁) (P₂.data s₂)
  have hR₁ := OrdinaryStage.roundBoundaryData G φ a₁ F₁ aL₁
  have hR₂ := OrdinaryStage.roundBoundaryData G φ a₂ F₂ aL₂
  refine ⟨K, fun b r t ht x ↦ ?_⟩
  rcases ht with rfl | rfl
  · exact K.lower_boundary_preserved J₀
      (fun y ↦ hR₁ P₁ s₁ 0 (Or.inl rfl) y)
      (fun y ↦ hR₂ P₂ s₂ 0 (Or.inl rfl) y) b r x
  · exact K.upper_boundary_preserved J₀
      (fun y ↦ hR₁ P₁ s₁ 1 (Or.inr rfl) y)
      (fun y ↦ hR₂ P₂ s₂ 1 (Or.inr rfl) y) b r x

/-- Every ordinary-to-cylindrical physical end pair and final-time frame pair (in both directions)
admits a `CompactContinuationFamily`. -/
theorem ordinaryToCylindrical_compactContinuationFamily
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    (a_cyl : Dart E → Vec3) (i : Finset E × Bool) :
    Nonempty (CompactContinuationFamily (P.data s)
      (originalHeightData hRef upper hUpper a_cyl i)) ∧
    Nonempty (CompactContinuationFamily (originalHeightData hRef upper hUpper a_cyl i)
      (P.data s)) ∧
    Nonempty (CompactContinuationFamily (chordFinalFrameData (P.data s) hσₛ)
      (originalFinalData hRef upper hUpper a_cyl i)) ∧
    Nonempty (CompactContinuationFamily (originalFinalData hRef upper hUpper a_cyl i)
      (chordFinalFrameData (P.data s) hσₛ)) :=
  ⟨exists_compactContinuationFamily _ _,
   exists_compactContinuationFamily _ _,
   exists_compactContinuationFamily _ _,
   exists_compactContinuationFamily _ _⟩

end CompactSphereProduct

end JainFirst.Unconditional.ContinuationData
