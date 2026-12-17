module

public import JainFirst.Pairwise.NativeCylindricalSplitCompact
public import JainFirst.Pairwise.NativePlanarProjection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A constructed shared zero-H cylindrical datum

The compact block preserves the three entire prescribed end ACS paths near their
whole horizontal lines. For zero-H compact end data these are the exact end
equations. The planar block is globally standard i with no mixed
blocks. The lower endpoint is the actual common compact lower structure on the
whole planar target. In particular these exact formulas hold near both chosen
whole lower graphs and near every complete end-generator fibre.

This baseline does not provide generic regularity. It is expressed on the
literal product ℂ×M; any regrouping of the native sphere factors or edge-first
ambient requires the corresponding proved form/ACS transport.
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

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IA" => ModelWithCorners.prod Iℂ I

def planarStructure : SmoothAlmostComplexStructure Iℂ ℂ :=
  (AlmostComplexStructure.ofComplexModule ℂ).constSmooth

theorem planarStructure_compatible :
    stdComplexSymplecticForm.constSmooth.Compatible planarStructure :=
  SymplecticForm.compatible_constSmooth_iff.mpr stdComplexSymplecticForm_compatible

/-- The actual ambient form, with the original compact factor retained. -/
abbrev ambientForm : SmoothTwoForm IA (ℂ × M) :=
  stdComplexSymplecticForm.constSmooth.prod σ

def verticalBlock (t : ℝ) (p : ℂ × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  (compactStructure h₀ Q c (t, p.1)).almostComplexStructureAt p.2

theorem verticalBlock_smooth :
    ContMDiff (𝓘(ℝ).prod IA) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × (ℂ × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (verticalBlock h₀ Q c q.1 q.2).toLinearMap.toContinuousLinearMap) := by
  have hr : ContMDiff (𝓘(ℝ).prod IA) ((𝓘(ℝ).prod Iℂ).prod I) ∞
      (fun q : ℝ × (ℂ × M) ↦ ((q.1, q.2.1), q.2.2)) :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have he (q : ℝ × (ℂ × M)) :
      (verticalBlock h₀ Q c q.1 q.2).toLinearMap.toContinuousLinearMap =
        (compactStructure h₀ Q c (q.1, q.2.1)).toEndomorphism q.2.2 := by
    simp only [verticalBlock, SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    apply ContinuousLinearMap.coe_injective
    exact LinearMap.coe_toContinuousLinearMap _
  apply ((compactStructure_smooth h₀ Q c).comp hr).congr
  intro q
  exact congrArg (fun A : TangentSpace I q.2.2 →L[ℝ] TangentSpace I q.2.2 ↦
    TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2 A) (he q)

/-- One compatible ambient structure at each time; the compact block may
depend on the planar point while the actual projection remains standard. -/
def ambientStructure (t : ℝ) : SmoothAlmostComplexStructure IA (ℂ × M) :=
  SmoothAlmostComplexStructure.prodFamily planarStructure (verticalBlock h₀ Q c t)
    ((verticalBlock_smooth h₀ Q c).comp (contMDiff_const.prodMk contMDiff_id))

theorem ambientStructure_smooth :
    ContMDiff (𝓘(ℝ).prod IA) (ModelWithCorners.prod IA 𝓘(ℝ, (ℂ × E) →L[ℝ] (ℂ × E))) ∞
      (fun q : ℝ × (ℂ × M) ↦ TotalSpace.mk' ((ℂ × E) →L[ℝ] (ℂ × E))
        (E := fun x : ℂ × M ↦ TangentSpace IA x →L[ℝ] TangentSpace IA x) q.2
        ((ambientStructure h₀ Q c q.1).toEndomorphism q.2)) :=
  SmoothAlmostComplexStructure.contMDiff_prodFamily_family planarStructure
    (verticalBlock_smooth h₀ Q c)

theorem ambientStructure_compatible (t : ℝ) :
    (ambientForm (σ := σ) : SmoothTwoForm IA (ℂ × M)).Compatible (ambientStructure h₀ Q c t) :=
  SmoothAlmostComplexStructure.compatible_prodFamily planarStructure
    (verticalBlock h₀ Q c t)
    ((verticalBlock_smooth h₀ Q c).comp (contMDiff_const.prodMk contMDiff_id))
    planarStructure_compatible h₀.isNondegenerate
    (fun p ↦ (compactStructure_compatible h₀ Q c (t, p.1)).compatibleAt p.2)

def ambientFamily : ContMDiffAlmostComplexStructureFamily IA (ℂ × M) 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff (fun q ↦ (ambientStructure h₀ Q c q.1).toEndomorphism q.2)
    (ambientStructure_smooth h₀ Q c)
    (fun q v ↦ (ambientStructure h₀ Q c q.1).apply_apply q.2 v)

private theorem ambientFamily_apply (t : ℝ) (p : ℂ × M) (v : TangentSpace IA p) :
    (ambientFamily h₀ Q c).tangentEndomorphism (t, p) v =
      (ambientStructure h₀ Q c t).toEndomorphism p v := by
  unfold ambientFamily
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  exact DFunLike.congr_fun
    (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (t, p)) v

/-- The single actual native datum. No supplied compatible extension,
projection equation or desired end readback is a constructor premise. -/
def data : StripData (I := IA) (M := ℂ × M) (ambientForm (σ := σ) : SmoothTwoForm IA (ℂ × M)) where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := ambientFamily h₀ Q c
  tame t p v hv := by
    rw [ambientFamily_apply]
    exact (SmoothTwoForm.tames_iff.mp (ambientStructure_compatible h₀ Q c t).tames) p v hv
  invariant t p v w := by
    rw [ambientFamily_apply, ambientFamily_apply]
    exact (SmoothTwoForm.invariant_iff.mp (ambientStructure_compatible h₀ Q c t).invariant) p v w

@[simp] theorem data_hamiltonian (t : ℝ) (p : ℂ × M) :
    (data h₀ Q c).hamiltonian (t, p) = 0 := rfl

theorem data_block (t : ℝ) (p : ℂ × M) (v : TangentSpace IA p) :
    (data h₀ Q c).complexStructure.tangentEndomorphism (t, p) v =
      (Complex.I * v.1, (compactStructure h₀ Q c (t, p.1)).toEndomorphism p.2 v.2) := by
  change (ambientFamily h₀ Q c).tangentEndomorphism (t, p) v = _
  rw [ambientFamily_apply, ambientStructure]
  have h := SmoothAlmostComplexStructure.prodFamily_apply planarStructure
    (verticalBlock h₀ Q c t)
    ((verticalBlock_smooth h₀ Q c).comp (contMDiff_const.prodMk contMDiff_id)) p v
  simpa only [planarStructure, verticalBlock, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_symm_apply,
    AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, smul_eq_mul] using h

/-- The prescribed entire end ACS family is exactly the compact block on a
neighborhood of the whole planar end line, uniformly in compact target point. -/
theorem data_at_end {c : ℝ} (hc : 0 < c) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ nativeCylindricalEndNeighborhood c i)
    (x : M) (v : TangentSpace IA (z, x)) :
    (data h₀ Q c).complexStructure.tangentEndomorphism (t, (z, x)) v =
      (Complex.I * v.1, (Q i).complexStructure.tangentEndomorphism (t, x) v.2) := by
  rw [data_block, compactStructure_at_end h₀ Q hc i t hz]
  congr 1
  change ((Q i).complexStructure.freezeSmooth t).toEndomorphism x v.2 = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact ((Q i).complexStructure.tangentEndomorphism_apply (t, x) v.2).symm

/-- The same end Hamiltonian is retained whenever that original compact end
is zero-H. Actual `chordFinalFrameData` supplies this hypothesis by reflexivity;
the generic ACS interpolation does not retain an arbitrary nonzero Hamiltonian. -/
theorem data_at_zeroHamiltonian_end (i : Fin 3)
    (hZero : ∀ t x, (Q i).hamiltonian (t, x) = 0)
    (t : ℝ) (z : ℂ) (x : M) :
    (data h₀ Q c).hamiltonian (t, (z, x)) = (Q i).hamiltonian (t, x) := by
  rw [data_hamiltonian, hZero]

/-- The transported lower structure holds on the whole target, hence on
both entire lower graphs and every member of their moving family. -/
theorem data_at_lower
    (hLower : ∀ i, (Q i).complexStructure.freezeSmooth 0 = J₀)
    (p : ℂ × M) (v : TangentSpace IA p) :
    (data h₀ Q c).complexStructure.tangentEndomorphism (0, p) v =
      (Complex.I * v.1, J₀.toEndomorphism p.2 v.2) := by
  rw [data_block, compactStructure_at_lower h₀ Q c hLower]

/-- The actual planar projection intertwines J with i everywhere. This is
stronger than the required whole-lower/end/exterior neighborhood clauses. -/
theorem data_planar_block (t : ℝ) (p : ℂ × M) (v : TangentSpace IA p) :
    ((data h₀ Q c).complexStructure.tangentEndomorphism (t, p) v).1 = Complex.I * v.1 := by
  rw [data_block]

theorem data_hamiltonianVectorField (t : ℝ) (p : ℂ × M) :
    (ambientForm (σ := σ) : SmoothTwoForm IA (ℂ × M)).hamiltonianVectorField
      (fun x ↦ (data h₀ Q c).hamiltonian (t, x)) p = 0 := by
  change (ambientForm (σ := σ) : SmoothTwoForm IA (ℂ × M)).hamiltonianVectorField
    (fun _ ↦ (0 : ℝ)) p = 0
  rw [SmoothTwoForm.hamiltonianVectorField_const]
  rfl

end JainFirst.Pairwise.NativeCylindricalSplit
