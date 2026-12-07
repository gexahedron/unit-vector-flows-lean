module

public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.Abel
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Smooth relative continuation families and literal compatible interpolation

The parameter is retained together with the original strip coordinates. These
constructors interpolate actual Hamiltonians and compatible target structures;
they neither select a continuation member nor identify different choices.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ) S)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Equality of the actual Hamiltonian and full target structure on one
longitudinal/transverse slice. The two domain points may differ by translation. -/
def AgreesAt (D D' : ContinuationData form) (z z' : R2) : Prop :=
  (∀ x, D.hamiltonian (z, x) = D'.hamiltonian (z', x)) ∧
  ∀ x, D.complexStructure.tangentEndomorphism (z, x) =
    D'.complexStructure.tangentEndomorphism (z', x)

theorem AgreesAt.refl (D : ContinuationData form) (z : R2) :
    AgreesAt D D z z := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem AgreesAt.symm {D D' : ContinuationData form} {z z' : R2}
    (h : AgreesAt D D' z z') : AgreesAt D' D z' z :=
  ⟨fun x ↦ (h.1 x).symm, fun x ↦ (h.2 x).symm⟩

theorem AgreesAt.trans {D D' D'' : ContinuationData form} {z z' z'' : R2}
    (h : AgreesAt D D' z z') (h' : AgreesAt D' D'' z' z'') :
    AgreesAt D D'' z z'' :=
  ⟨fun x ↦ (h.1 x).trans (h'.1 x), fun x ↦ (h.2 x).trans (h'.2 x)⟩

/-- A family with joint smoothness in the retained homotopy parameter,
the two original strip coordinates, and the original target point. -/
structure SmoothFamily (form : SmoothTwoForm I M) where
  hamiltonian : C^∞⟮(P).prod I, (ℝ × R2) × M; 𝓘(ℝ), ℝ⟯
  complexStructure : ContMDiffAlmostComplexStructureFamily I M P (ℝ × R2) ⊤
  tame : ∀ (q : ℝ × R2) (x : M) (v : TangentSpace I x), v ≠ 0 →
    0 < form.eval₂ x v (complexStructure.tangentEndomorphism (q, x) v)
  invariant : ∀ (q : ℝ × R2) (x : M) (v w : TangentSpace I x),
    form.eval₂ x (complexStructure.tangentEndomorphism (q, x) v)
      (complexStructure.tangentEndomorphism (q, x) w) = form.eval₂ x v w

namespace SmoothFamily

/-- Freeze only the homotopy parameter, retaining the literal native datum. -/
def data (F : SmoothFamily form) (R : ℝ) : ContinuationData form where
  hamiltonian := ⟨fun q ↦ F.hamiltonian ((R, q.1), q.2),
    F.hamiltonian.contMDiff.comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)⟩
  complexStructure := F.complexStructure.comp
    ⟨fun z ↦ (R, z), contMDiff_const.prodMk contMDiff_id⟩
  tame z x v hv := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using F.tame (R, z) x v hv
  invariant z x v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using F.invariant (R, z) x v w

@[simp] theorem data_hamiltonian (F : SmoothFamily form) (R : ℝ) (z : R2) (x : M) :
    (F.data R).hamiltonian (z, x) = F.hamiltonian ((R, z), x) := rfl

@[simp] theorem data_structure (F : SmoothFamily form) (R : ℝ) (z : R2) (x : M) :
    (F.data R).complexStructure.tangentEndomorphism (z, x) =
      F.complexStructure.tangentEndomorphism ((R, z), x) := by
  simp only [data, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk]

theorem jointSmooth_hamiltonian (F : SmoothFamily form) :
    ContMDiff ((P).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ (F.data q.1.1).hamiltonian (q.1.2, q.2)) :=
  F.hamiltonian.contMDiff

theorem jointSmooth_structure (F : SmoothFamily form) :
    ContMDiff ((P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × R2) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((F.data q.1.1).complexStructure.tangentEndomorphism (q.1.2, q.2))) :=
  F.complexStructure.contMDiff_tangentEndomorphism

/-- The parameter-independent family of one supplied native datum. -/
def constant (D : ContinuationData form) : SmoothFamily form where
  hamiltonian := ⟨fun q ↦ D.hamiltonian (q.1.2, q.2),
    D.hamiltonian.contMDiff.comp (contMDiff_fst.snd.prodMk contMDiff_snd)⟩
  complexStructure := D.complexStructure.comp ⟨Prod.snd, contMDiff_snd⟩
  tame q x v hv := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using D.tame q.2 x v hv
  invariant q x v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using D.invariant q.2 x v w

theorem constant_agrees (D : ContinuationData form) (R : ℝ) (z : R2) :
    AgreesAt ((constant D).data R) D z z := by
  constructor
  · intro x
    rfl
  · intro x
    rw [data_structure]
    simp only [constant, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk]

/-- Translate one supplied datum by the smooth original-coordinate map
(s,t) ↦ (s + sign R,t). No map or end datum is reselected. -/
def translated (D : ContinuationData form) (sign : ℝ) : SmoothFamily form := by
  let f : ℝ × R2 → R2 := fun q ↦ (q.2.1 + sign * q.1, q.2.2)
  have hs : ContMDiff P 𝓘(ℝ) ∞ (fun q : ℝ × R2 ↦ q.2.1) :=
    contDiff_fst.contMDiff.comp contMDiff_snd
  have ht : ContMDiff P 𝓘(ℝ) ∞ (fun q : ℝ × R2 ↦ q.2.2) :=
    contDiff_snd.contMDiff.comp contMDiff_snd
  have hf : ContMDiff P S ∞ f :=
    (hs.add (contMDiff_const.mul contMDiff_fst)).prodMk_space ht
  exact
    { hamiltonian := ⟨fun q ↦ D.hamiltonian (f q.1, q.2),
        D.hamiltonian.contMDiff.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd)⟩
      complexStructure := D.complexStructure.comp ⟨f, hf⟩
      tame q x v hv := by
        simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using D.tame (f q) x v hv
      invariant q x v w := by
        simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk] using
          D.invariant (f q) x v w }

theorem translated_agrees (D : ContinuationData form) (sign R : ℝ) (z : R2) :
    AgreesAt ((translated D sign).data R) D z (z.1 + sign * R, z.2) := by
  constructor
  · intro x
    rfl
  · intro x
    rw [data_structure]
    simp only [translated, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk]

theorem freeze_compatible (F : SmoothFamily form) (q : ℝ × R2) :
    form.Compatible (F.complexStructure.freezeSmooth q) := by
  refine ⟨SmoothTwoForm.invariant_iff.mpr ?_, SmoothTwoForm.tames_iff.mpr ?_⟩
  · intro x v w
    change form.eval₂ x ((F.complexStructure.freezeSmooth q).toEndomorphism x v)
      ((F.complexStructure.freezeSmooth q).toEndomorphism x w) = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact F.invariant q x v w
  · intro x v hv
    change 0 < form.eval₂ x v ((F.complexStructure.freezeSmooth q).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact F.tame q x v hv

theorem contMDiff_freeze (F : SmoothFamily form) :
    ContMDiff ((P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ℝ × R2) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((F.complexStructure.freezeSmooth q.1).toEndomorphism q.2)) := by
  simpa only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] using
    F.complexStructure.contMDiff

variable [FiniteDimensional ℝ E]

/-- Interpolate actual frozen compatible structures with the supplied smooth clock. -/
def blendStructure (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (q : ℝ × R2) : SmoothAlmostComplexStructure I M :=
  (F.freeze_compatible q).cayleyPath (G.freeze_compatible q).tames (a q)

theorem blendStructure_compatible (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (q : ℝ × R2) : form.Compatible (blendStructure F G a q) :=
  (F.freeze_compatible q).compatible_cayleyPath (G.freeze_compatible q) (a q)

/-- Jointly smooth interpolation of whole continuation families. The smooth
transition is constant outside [0,1], including all derivatives at its ends. -/
def blend (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (ha : ContMDiff P 𝓘(ℝ) ∞ a) : SmoothFamily form where
  hamiltonian := ⟨fun q ↦ F.hamiltonian q + Real.smoothTransition (a q.1) *
      (G.hamiltonian q - F.hamiltonian q),
    F.hamiltonian.contMDiff.add
      (((Real.smoothTransition.contDiff.contMDiff.comp ha).comp contMDiff_fst).mul
        (G.hamiltonian.contMDiff.sub F.hamiltonian.contMDiff))⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun q ↦ (blendStructure F G a q.1).toEndomorphism q.2)
    (SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
      (F.freeze_compatible) (fun q ↦ (G.freeze_compatible q).tames)
      F.contMDiff_freeze G.contMDiff_freeze ha)
    (fun q v ↦ (blendStructure F G a q.1).apply_apply q.2 v)
  tame q x v hv := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply] using
      (SmoothTwoForm.tames_iff.mp (blendStructure_compatible F G a q).tames) x v hv
  invariant q x v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply] using
      (SmoothTwoForm.invariant_iff.mp (blendStructure_compatible F G a q).invariant) x v w

theorem blend_left (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (ha : ContMDiff P 𝓘(ℝ) ∞ a) {R : ℝ} {z : R2} (h : a (R, z) ≤ 0) :
    AgreesAt ((blend F G a ha).data R) (F.data R) z z := by
  constructor
  · intro x
    change F.hamiltonian ((R, z), x) + Real.smoothTransition (a (R, z)) *
      (G.hamiltonian ((R, z), x) - F.hamiltonian ((R, z), x)) = _
    rw [Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    rfl
  · intro x
    change (blendStructure F G a (R, z)).toEndomorphism x = _
    unfold blendStructure
    rw [SmoothTwoForm.Compatible.cayleyPath_of_nonpos _ _ h,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rfl

theorem blend_right (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (ha : ContMDiff P 𝓘(ℝ) ∞ a) {R : ℝ} {z : R2} (h : 1 ≤ a (R, z)) :
    AgreesAt ((blend F G a ha).data R) (G.data R) z z := by
  constructor
  · intro x
    change F.hamiltonian ((R, z), x) + Real.smoothTransition (a (R, z)) *
      (G.hamiltonian ((R, z), x) - F.hamiltonian ((R, z), x)) = _
    rw [Real.smoothTransition.one_of_one_le h, one_mul]
    change F.hamiltonian ((R, z), x) +
      (G.hamiltonian ((R, z), x) - F.hamiltonian ((R, z), x)) =
        G.hamiltonian ((R, z), x)
    abel
  · intro x
    change (blendStructure F G a (R, z)).toEndomorphism x = _
    unfold blendStructure
    rw [SmoothTwoForm.Compatible.cayleyPath_of_one_le _ _ h,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rfl

/-- If the two original slices agree, the whole compatible interpolation
retains that slice, including its full target structure. -/
theorem blend_agrees (F G : SmoothFamily form) (a : ℝ × R2 → ℝ)
    (ha : ContMDiff P 𝓘(ℝ) ∞ a) (D : ContinuationData form)
    (R : ℝ) (z w : R2)
    (hF : AgreesAt (F.data R) D z w) (hG : AgreesAt (G.data R) D z w) :
    AgreesAt ((blend F G a ha).data R) D z w := by
  have hFG : F.complexStructure.freezeSmooth (R, z) =
      G.complexStructure.freezeSmooth (R, z) := by
    apply SmoothAlmostComplexStructure.ext
    intro x v
    change (F.complexStructure.freezeSmooth (R, z)).toEndomorphism x v =
      (G.complexStructure.freezeSmooth (R, z)).toEndomorphism x v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
      ((hF.2 x).trans (hG.2 x).symm)
  constructor
  · intro x
    change F.hamiltonian ((R, z), x) + Real.smoothTransition (a (R, z)) *
      (G.hamiltonian ((R, z), x) - F.hamiltonian ((R, z), x)) =
        D.hamiltonian (w, x)
    have hFx := hF.1 x
    have hGx := hG.1 x
    change F.hamiltonian ((R, z), x) = _ at hFx
    change G.hamiltonian ((R, z), x) = _ at hGx
    rw [hFx, hGx, sub_self, mul_zero, add_zero]
  · intro x
    change (blendStructure F G a (R, z)).toEndomorphism x = _
    unfold blendStructure
    rw [(F.freeze_compatible (R, z)).cayleyPath_congr
      (G.freeze_compatible (R, z)).tames (F.freeze_compatible (R, z)) (F.freeze_compatible (R, z)).tames
      rfl hFG.symm, SmoothTwoForm.Compatible.cayleyPath_self,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact hF.2 x

end SmoothFamily

end JainFirst.Pairwise.NativeRelativeContinuation
