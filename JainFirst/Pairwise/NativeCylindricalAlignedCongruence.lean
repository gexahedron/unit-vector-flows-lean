module

public import JainFirst.Pairwise.NativeCylindricalAlignedSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitCompact
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Pointwise dependence of the actual cylindrical extension

The compact interpolation is a composition of three pointwise Cayley
formulas. Agreement of the lower structure and three end structures at
one compact point and one time therefore implies agreement of the entire
cylindrical tangent endomorphism over that point. No agreement away from
the specified point, and no global equality of the end paths, is assumed.
This is the ingredient needed for one common frozen set over an end family.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAlignedCongruence

open Floer NativeCylindricalSplit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Compact

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ J₁ : SmoothAlmostComplexStructure I M}

/-- The three-step compatible interpolation depends only on the four
endomorphisms at the actual point, with the original interpolation weights. -/
theorem compactStructure_toEndomorphism_congr
    (h₀ : σ.Compatible J₀) (h₁ : σ.Compatible J₁)
    (Q Q' : Fin 3 → StripData σ) (c t : ℝ) (z : ℂ) (x : M)
    (hLower : J₀.toEndomorphism x = J₁.toEndomorphism x)
    (hEnds : ∀ i, (Q i).complexStructure.tangentEndomorphism (t, x) =
      (Q' i).complexStructure.tangentEndomorphism (t, x)) :
    (compactStructure h₀ Q c (t, z)).toEndomorphism x =
      (compactStructure h₁ Q' c (t, z)).toEndomorphism x := by
  have hFreeze (i : Fin 3) :
      ((Q i).complexStructure.freezeSmooth t).toEndomorphism x =
        ((Q' i).complexStructure.freezeSmooth t).toEndomorphism x := by
    ext v
    simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact ((Q i).complexStructure.freeze_apply t x v).trans
      ((DFunLike.congr_fun (hEnds i) v).trans
        ((Q' i).complexStructure.freeze_apply t x v).symm)
  simp only [compactStructure, compactTwo, compactOne,
    SmoothTwoForm.Compatible.cayleyPath_toEndomorphism, hLower, hFreeze]

end Compact

section EdgeFirst

variable (D : Type) [Fintype D]

local notation "Compact" => (UnitSphere × UnitSphere) × (D → UnitSphere)
local notation "Icompact" =>
  ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D)
local notation "Edge" => CobordismFixedBoundaryAmbient (D → UnitSphere)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Pointwise compact agreement propagates through the literal native
edge-first cylinder, including both compact components and the planar block. -/
theorem edgeFirst_tangentEndomorphism_congr
    {J₀ J₁ : SmoothAlmostComplexStructure Icompact Compact}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm D).Compatible J₀)
    (h₁ : (NativeCylindricalEdgeFirst.compactForm D).Compatible J₁)
    (Q Q' : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm D))
    (c t : ℝ) (p : Edge)
    (hLower : J₀.toEndomorphism (p.1.2, p.2) = J₁.toEndomorphism (p.1.2, p.2))
    (hEnds : ∀ i, (Q i).complexStructure.tangentEndomorphism (t, (p.1.2, p.2)) =
      (Q' i).complexStructure.tangentEndomorphism (t, (p.1.2, p.2))) :
    (NativeCylindricalEdgeFirst.data D h₀ Q c).complexStructure.tangentEndomorphism (t, p) =
      (NativeCylindricalEdgeFirst.data D h₁ Q' c).complexStructure.tangentEndomorphism (t, p) := by
  ext v
  rw [NativeCylindricalEdgeFirst.data_block, NativeCylindricalEdgeFirst.data_block]
  rw [compactStructure_toEndomorphism_congr h₀ h₁ Q Q' c t p.1.1
    (p.1.2, p.2) hLower hEnds]

end EdgeFirst

section OriginalCoordinates

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

/-- The selected-edge coordinate pullback preserves pointwise agreement
of the literal full-dart end equations at the assembled compact point. -/
theorem compactData_tangentEndomorphism_congr
    (P Q : StripData (sphereProductForm (Dart E))) (t : ℝ)
    (x : NativeCylindricalReindex.Compact edge)
    (h : P.complexStructure.tangentEndomorphism
      (t, NativeCylindricalReindex.assemble edge x) =
      Q.complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble edge x)) :
    (NativeCylindricalOriginalEnds.compactData edge P).complexStructure.tangentEndomorphism
      (t, x) =
      (NativeCylindricalOriginalEnds.compactData edge Q).complexStructure.tangentEndomorphism
        (t, x) := by
  have hFrozen : (P.complexStructure.freezeSmooth t).toEndomorphism
      (NativeCylindricalReindex.assemble edge x) =
    (Q.complexStructure.freezeSmooth t).toEndomorphism
      (NativeCylindricalReindex.assemble edge x) := by
    ext v
    simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact (P.complexStructure.freeze_apply t _ v).trans
      ((DFunLike.congr_fun h v).trans (Q.complexStructure.freeze_apply t _ v).symm)
  have hCompactFrozen :
      ((NativeCylindricalOriginalEnds.compactData edge P).complexStructure.freezeSmooth t).toEndomorphism x =
      ((NativeCylindricalOriginalEnds.compactData edge Q).complexStructure.freezeSmooth t).toEndomorphism x := by
    rw [NativeCylindricalOriginalEnds.compactData_freezeSmooth,
      NativeCylindricalOriginalEnds.compactData_freezeSmooth]
    simp only [NativeCylindricalOriginalEnds.compactStructure,
      SmoothAlmostComplexStructure.pullback_toEndomorphism,
      NativeCylindricalReindex.coordinateDiffeomorph_symm_apply]
    exact congrArg _ hFrozen
  ext v
  have hv := DFunLike.congr_fun hCompactFrozen v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism] at hv
  have hP := (NativeCylindricalOriginalEnds.compactData edge P).complexStructure.freeze_apply t x v
  have hQ := (NativeCylindricalOriginalEnds.compactData edge Q).complexStructure.freeze_apply t x v
  exact hP.symm.trans (hv.trans hQ)

end OriginalCoordinates

end JainFirst.Pairwise.NativeCylindricalAlignedCongruence

namespace JainFirst.Pairwise.NativeCylindricalAligned

open Floer NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (B C : AlignedEndReferences E) (s : Finset E) (a : Dart E → Vec3)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Edge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

/-- Agreement of the actual aligned compact data at one point gives
agreement of the actual shared cylindrical data over the same point. -/
theorem actualSharedData_tangentEndomorphism_congr
    (c t : ℝ) (p : Edge)
    (hLower : (actualCompactLower edge B a).toEndomorphism (p.1.2, p.2) =
      (actualCompactLower edge C a).toEndomorphism (p.1.2, p.2))
    (hEnds : ∀ i, (actualCompactEnds edge B s a i).complexStructure.tangentEndomorphism
      (t, (p.1.2, p.2)) =
      (actualCompactEnds edge C s a i).complexStructure.tangentEndomorphism
        (t, (p.1.2, p.2))) :
    (actualSharedData edge B s a c).complexStructure.tangentEndomorphism (t, p) =
      (actualSharedData edge C s a c).complexStructure.tangentEndomorphism (t, p) :=
  NativeCylindricalAlignedCongruence.edgeFirst_tangentEndomorphism_congr RD
    (actualCompactLower_compatible edge B a) (actualCompactLower_compatible edge C a)
    (actualCompactEnds edge B s a) (actualCompactEnds edge C s a) c t p hLower hEnds

/-- Convenient form retaining one common lower structure, while requiring
only pointwise agreement of the three original compact end structures. -/
theorem actualSharedData_tangentEndomorphism_congr_of_lower_eq
    (c t : ℝ) (p : Edge)
    (hLower : actualCompactLower edge B a = actualCompactLower edge C a)
    (hEnds : ∀ i, (actualCompactEnds edge B s a i).complexStructure.tangentEndomorphism
      (t, (p.1.2, p.2)) =
      (actualCompactEnds edge C s a i).complexStructure.tangentEndomorphism
        (t, (p.1.2, p.2))) :
    (actualSharedData edge B s a c).complexStructure.tangentEndomorphism (t, p) =
      (actualSharedData edge C s a c).complexStructure.tangentEndomorphism (t, p) :=
  actualSharedData_tangentEndomorphism_congr edge B C s a c t p
    (congrArg (fun J : SmoothAlmostComplexStructure Icompact Compact ↦
      J.toEndomorphism (p.1.2, p.2)) hLower) hEnds

/-- Full-path agreement is a corollary of the pointwise theorem and does
not require equality of the surrounding bundles or their proofs. -/
theorem actualSharedData_complexStructure_congr
    (c : ℝ)
    (hLower : actualCompactLower edge B a = actualCompactLower edge C a)
    (hEnds : ∀ i, (actualCompactEnds edge B s a i).complexStructure =
      (actualCompactEnds edge C s a i).complexStructure) :
    (actualSharedData edge B s a c).complexStructure =
      (actualSharedData edge C s a c).complexStructure := by
  apply ContMDiffAlmostComplexStructureFamily.ext
  intro q v
  have hPoint := actualSharedData_tangentEndomorphism_congr_of_lower_eq
    edge B C s a c q.1 q.2 hLower
    (fun i ↦ congrArg (fun J ↦ J.tangentEndomorphism (q.1, (q.2.1.2, q.2.2))) (hEnds i))
  convert! (transparency := .all) (postTransparency := .all)
    (DFunLike.congr_fun hPoint v) using 0

/-- The complete cylindrical comparison can be supplied directly in the
original full-dart end coordinates, at the same actual compact point. -/
theorem actualSharedData_tangentEndomorphism_congr_of_originalEnds
    (c t : ℝ) (p : Edge)
    (hLower : actualCompactLower edge B a = actualCompactLower edge C a)
    (hEnds : ∀ i, (originalFinalData B a (endIndex edge s i)).complexStructure.tangentEndomorphism
      (t, NativeCylindricalReindex.assemble edge (p.1.2, p.2)) =
      (originalFinalData C a (endIndex edge s i)).complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble edge (p.1.2, p.2))) :
    (actualSharedData edge B s a c).complexStructure.tangentEndomorphism (t, p) =
      (actualSharedData edge C s a c).complexStructure.tangentEndomorphism (t, p) := by
  apply actualSharedData_tangentEndomorphism_congr_of_lower_eq edge B C s a c t p hLower
  intro i
  exact NativeCylindricalAlignedCongruence.compactData_tangentEndomorphism_congr edge
    (originalFinalData B a (endIndex edge s i)) (originalFinalData C a (endIndex edge s i))
    t (p.1.2, p.2) (hEnds i)

end JainFirst.Pairwise.NativeCylindricalAligned
