module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyUniformWeightFredholm
public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback

/-!
# FJ, generic form: the product-frame Fredholm property for an admissible family (agent `dfj`)

Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_PROOF.md` (package FJ-seed); plan
`research/agents/cyl_end_data/diagonal/survey/PLAN.md` §2.2.

`family_productFrameFredholm`: for any admissible family `F : Family D W base` over a zero-Hamiltonian baseline and
any literal Lagrangian embedded sides `j₀` (on `ℝ × N₀`, the shape of the lower graph brane) and `j₁` with ranges
`L₀, L₁`, finitely many baseline chords, transverse intersections and baseline chords avoiding the closure of the free
region: one window `η > 0`, chosen before the Hilbert parameter and the strip, such that every strip of every member
`F.data b` has `ProductFrameFredholmAt` at every weight `0 < δ < η`.

This is `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`
(`CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`) with the inclusion
`cobordismFixedBoundary_fullAmbientInclusion D`; its hypotheses are discharged as in
`Stationary.family_stationary_cap` (`CylindricalRegularity/Stationary/Main.lean:83`): chord points through the zero
Hamiltonian, the chord cover by `Family.chordEquiv`, the closed frozen set `closure (freeRegion D W)` and
`Family.frozen`. No hypothesis restates the conclusion.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalRegularity.Diagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance fredholmGenericFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance fredholmGenericVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance fredholmGenericSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]

local instance fredholmGenericRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {base : StripData (form D)}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **FJ for an admissible family (generic).** For an admissible family `F` over a zero-H baseline, literal
Lagrangian embedded sides `j₀, j₁` with ranges `L₀, L₁`, finitely many baseline chords, transverse intersections of
the two sides, and baseline chords avoiding the closure of the free region: one window `η > 0` such that for every
weight `0 < δ < η`, every Hilbert parameter `b` and every strip `u` of `F.data b`, the product-frame Fredholm property
`ProductFrameFredholmAt D (F.data b) j₀ j₁ hRange₀ hRange₁ u δ` holds. -/
theorem family_productFrameFredholm (hBase : ∀ t x, base.hamiltonian (t, x) = 0) (F : Family D W base)
    (j₀ : SmoothEmbedding (𝓘(ℝ).prod I₀) (Model D) ∞ (ℝ × N₀) (Target D))
    (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
    {L₀ L₁ : Set (Target D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hL₀ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) j₀)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    [Finite (HamiltonianChord base L₀ L₁)]
    (hTrans : ∀ p q, j₀ p = j₁ q →
      IsCompl (LinearMap.range (mfderiv (𝓘(ℝ).prod I₀) (Model D) j₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ (Model D) j₁ q).toLinearMap))
    (hProt : ∀ (c : HamiltonianChord base L₀ L₁) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (t, c.val chordStart) ∉ closure (freeRegion D W)) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) L₀ L₁} (u : Strip (F.data b) input output),
      ProductFrameFredholmAt D (F.data b) j₀ j₁ hRange₀ hRange₁ u δ := by
  classical
  subst hRange₀ hRange₁
  have hZero (k : HilbertParameters) (t : ℝ) (x : Target D) : (F.data k).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian k]
    exact hBase t x
  have hp0 (c : HamiltonianChord base (range j₀) (range j₁)) : ∃ x, j₀ x = c.val chordStart :=
    c.property.1
  have hq0 (c : HamiltonianChord base (range j₀) (range j₁)) : ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := c.property.2.1
    exact ⟨y, hy.trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian base hBase c
      chordFinish)⟩
  choose p hp using hp0
  choose q hq using hq0
  obtain ⟨r, hr, η, hη, -, hAll⟩ :=
    exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
      (i := cobordismFixedBoundary_fullAmbientInclusion D) (A := base)
      (form_isSymplectic D) (stripData_freezeSmooth_compatible base 0) hL₀ hL₁ F.data hZero p q
      (fun c ↦ (hp c).trans (hq c).symm)
      (fun c ↦ hTrans (p c) (q c) ((hp c).trans (hq c).symm))
      (fun k g ↦ ⟨F.chordEquiv k _ _ g, hp _⟩) isClosed_closure
      (fun c t ht ↦ by
        rw [hp c]
        exact hProt c t ht)
      (fun k z hz ↦ F.frozen k z (Or.inr fun hz' ↦ hz (subset_closure hz')))
  refine ⟨η, hη, fun δ hδ hδη b input output u ↦ ⟨r, hr, (hAll b u).1, ?_⟩⟩
  intro Fr hCommon hProf
  obtain ⟨T, C₀, hC⟩ := (hAll b u).2 Fr hCommon hProf
  obtain ⟨C, hC0, hCz, -, hCd, hCF⟩ := hC δ hδ.le hδη
  exact ⟨T, C, hC0, hCz, hCd, hCF⟩

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm
