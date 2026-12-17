module

public import JainFirst.Pairwise.NativeCylindricalEndPlateaux
public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# One smooth compatible compact block retaining three entire end ACS paths

Three original compact StripData are inputs, not just their upper endpoints.
Sequential compatible Cayley paths use explicit native-height plateaux. On
each end neighborhood the result is that very datum at EVERY strip time.
At time zero a shared original lower structure is retained everywhere.
No desired ambient extension is assumed.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSplit

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (Q : Fin 3 → StripData σ) (c : ℝ)

local notation "L" => ModelWithCorners.prod (𝓘(ℝ)) (𝓘(ℝ, ℂ))

def compactOne (p : ℝ × ℂ) : SmoothAlmostComplexStructure I M :=
  h₀.cayleyPath (stripData_freezeSmooth_compatible (Q 0) p.1).tames
    (nativeCylindricalEndPlateau c 0 p.2.im)

theorem compactOne_compatible (p : ℝ × ℂ) : σ.Compatible (compactOne h₀ Q c p) :=
  h₀.compatible_cayleyPath (stripData_freezeSmooth_compatible (Q 0) p.1) _

def compactTwo (p : ℝ × ℂ) : SmoothAlmostComplexStructure I M :=
  (compactOne_compatible h₀ Q c p).cayleyPath
    (stripData_freezeSmooth_compatible (Q 1) p.1).tames
    (nativeCylindricalEndPlateau c 1 p.2.im)

theorem compactTwo_compatible (p : ℝ × ℂ) : σ.Compatible (compactTwo h₀ Q c p) :=
  (compactOne_compatible h₀ Q c p).compatible_cayleyPath
    (stripData_freezeSmooth_compatible (Q 1) p.1) _

/-- The actual single vertical block, with no supplied extension record. -/
def compactStructure (p : ℝ × ℂ) : SmoothAlmostComplexStructure I M :=
  (compactTwo_compatible h₀ Q c p).cayleyPath
    (stripData_freezeSmooth_compatible (Q 2) p.1).tames
    (nativeCylindricalEndPlateau c 2 p.2.im)

theorem compactStructure_compatible (p : ℝ × ℂ) :
    σ.Compatible (compactStructure h₀ Q c p) :=
  (compactTwo_compatible h₀ Q c p).compatible_cayleyPath
    (stripData_freezeSmooth_compatible (Q 2) p.1) _

omit [FiniteDimensional ℝ E] in
private theorem freeze_smooth (i : Fin 3) :
    ContMDiff (ModelWithCorners.prod L I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (((Q i).complexStructure.freezeSmooth q.1.1).toEndomorphism q.2)) := by
  have hpr : ContMDiff (ModelWithCorners.prod L I) (𝓘(ℝ).prod I) ∞
      (fun q : (ℝ × ℂ) × M ↦ (q.1.1, q.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have h := (Q i).complexStructure.contMDiff_tangentEndomorphism.comp hpr
  apply h.congr
  intro q
  simp only [Function.comp_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  congr 1

private theorem plateau_smooth (i : Fin 3) :
    ContMDiff L 𝓘(ℝ) ∞ (fun p : ℝ × ℂ ↦ nativeCylindricalEndPlateau c i p.2.im) :=
  (contDiff_nativeCylindricalEndPlateau c i).contMDiff.comp
    (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd)

theorem compactOne_smooth :
    ContMDiff (ModelWithCorners.prod L I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((compactOne h₀ Q c q.1).toEndomorphism q.2)) :=
  SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (fun _ : ℝ × ℂ ↦ h₀)
    (fun p ↦ (stripData_freezeSmooth_compatible (Q 0) p.1).tames)
    (J₀.toEndomorphism.contMDiff.comp contMDiff_snd) (freeze_smooth Q 0)
    (plateau_smooth c 0)

theorem compactTwo_smooth :
    ContMDiff (ModelWithCorners.prod L I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((compactTwo h₀ Q c q.1).toEndomorphism q.2)) :=
  SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (compactOne_compatible h₀ Q c)
    (fun p ↦ (stripData_freezeSmooth_compatible (Q 1) p.1).tames)
    (compactOne_smooth h₀ Q c) (freeze_smooth Q 1) (plateau_smooth c 1)

theorem compactStructure_smooth :
    ContMDiff (ModelWithCorners.prod L I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((compactStructure h₀ Q c q.1).toEndomorphism q.2)) :=
  SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (compactTwo_compatible h₀ Q c)
    (fun p ↦ (stripData_freezeSmooth_compatible (Q 2) p.1).tames)
    (compactTwo_smooth h₀ Q c) (freeze_smooth Q 2) (plateau_smooth c 2)

/-- The full original end ACS path is retained near its whole planar line,
with no alteration of its transverse-time path. With zero end Hamiltonian
(as for actual final-frame data), this is the structure part of the exact
unperturbed end-equation readback. -/
theorem compactStructure_at_end {c : ℝ} (hc : 0 < c) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ nativeCylindricalEndNeighborhood c i) :
    compactStructure h₀ Q c (t, z) = (Q i).complexStructure.freezeSmooth t := by
  have hy : |z.im - nativeCylindricalEndHeight c i| ≤ c / 2 := hz.le
  have hself := nativeCylindricalEndPlateau_one hc i hy
  have hother := fun j (hij : i ≠ j) ↦ nativeCylindricalEndPlateau_other_zero hc i j hij hy
  fin_cases i
  · change nativeCylindricalEndPlateau c 0 z.im = 1 at hself
    have h₁ := hother 1 (by decide)
    have h₂ := hother 2 (by decide)
    simp [compactStructure, compactTwo, compactOne, hself, h₁, h₂]
  · change nativeCylindricalEndPlateau c 1 z.im = 1 at hself
    have h₀' := hother 0 (by decide)
    have h₂ := hother 2 (by decide)
    simp [compactStructure, compactTwo, compactOne, hself, h₀', h₂]
  · change nativeCylindricalEndPlateau c 2 z.im = 1 at hself
    have h₀' := hother 0 (by decide)
    have h₁ := hother 1 (by decide)
    simp [compactStructure, compactTwo, compactOne, hself, h₀', h₁]

/-- Agreement of the ORIGINAL end paths at their lower endpoint propagates
through the constructed interpolation everywhere in the planar target. -/
theorem compactStructure_at_lower
    (hLower : ∀ i, (Q i).complexStructure.freezeSmooth 0 = J₀) (z : ℂ) :
    compactStructure h₀ Q c (0, z) = J₀ := by
  simp [compactStructure, compactTwo, compactOne, hLower]

end JainFirst.Pairwise.NativeCylindricalSplit
