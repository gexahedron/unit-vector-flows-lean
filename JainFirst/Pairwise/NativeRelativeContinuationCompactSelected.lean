module

public import JainFirst.Pairwise.NativeRelativeContinuationCompact
public import JainFirst.Unconditional.ContinuationData.Interfaces
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Relative homotopies at the same selected compact continuation members

The supplied admissible families and their supplied selected parameters are
retained literally. The construction applies to arbitrary compact endpoint
data, and hence to all ordinary-stage and cylindrical physical/final endpoint
pairs already carried by CompactContinuationFamily. Shared boundary target
structures remain fixed at every homotopy parameter.

The regularity of the supplied selected members can be carried unchanged by
the caller. No regularity, compactification, or weighted-count statement is
inferred from this data construction.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ) S)

section BoundaryStructure

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- A common boundary structure remains unchanged under the actual
compatible interpolation, even when the Hamiltonians differ there. -/
theorem SmoothFamily.blend_structure_eq (F G : SmoothFamily form)
    (a : ℝ × R2 → ℝ) (ha : ContMDiff P 𝓘(ℝ) ∞ a)
    (R : ℝ) (z : R2) (J : SmoothAlmostComplexStructure I M)
    (hF : ∀ x, (F.data R).complexStructure.tangentEndomorphism (z, x) =
      J.toEndomorphism x)
    (hG : ∀ x, (G.data R).complexStructure.tangentEndomorphism (z, x) =
      J.toEndomorphism x) (x : M) :
    ((SmoothFamily.blend F G a ha).data R).complexStructure.tangentEndomorphism
      (z, x) = J.toEndomorphism x := by
  have hFJ : F.complexStructure.freezeSmooth (R, z) = J := by
    apply SmoothAlmostComplexStructure.ext
    intro y v
    change (F.complexStructure.freezeSmooth (R, z)).toEndomorphism y v =
      J.toEndomorphism y v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L v) (hF y)
  have hGJ : G.complexStructure.freezeSmooth (R, z) = J := by
    apply SmoothAlmostComplexStructure.ext
    intro y v
    change (G.complexStructure.freezeSmooth (R, z)).toEndomorphism y v =
      J.toEndomorphism y v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L v) (hG y)
  have hJ : form.Compatible J := hFJ ▸ F.freeze_compatible (R, z)
  change (SmoothFamily.blendStructure F G a (R, z)).toEndomorphism x = _
  unfold SmoothFamily.blendStructure
  rw [(F.freeze_compatible (R, z)).cayleyPath_congr (G.freeze_compatible (R, z)).tames
    hJ hJ.tames hFJ hGJ,
    SmoothTwoForm.Compatible.cayleyPath_self]

/-- Every homotopy member retains a structure shared by the same original
autonomous endpoint and the two selected continuation members. -/
theorem compactRoundTrip_boundary (A : StripData form) (Kf Kr : ContinuationData form)
    (t : ℝ) (J : SmoothAlmostComplexStructure I M)
    (hA : ∀ x, A.complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (hF : ∀ s x, Kf.complexStructure.tangentEndomorphism ((s, t), x) =
      J.toEndomorphism x)
    (hR : ∀ s x, Kr.complexStructure.tangentEndomorphism ((s, t), x) =
      J.toEndomorphism x) (R s : ℝ) (x : M) :
    ((compactRoundTrip A Kf Kr).data R).complexStructure.tangentEndomorphism
      ((s, t), x) = J.toEndomorphism x := by
  apply SmoothFamily.blend_structure_eq _ _ _ _ R (s, t) J
  · intro y
    exact ((SmoothFamily.constant_agrees (ContinuationData.ofStripData A) R (s, t)).2 y).trans
      ((ofStripData_structure A (s, t) y).trans (hA y))
  · intro y
    apply SmoothFamily.blend_structure_eq _ _ _ _ R (s, t) J
    · intro w
      exact ((SmoothFamily.translated_agrees Kf 1 R (s, t)).2 w).trans
        (hF (s + 1 * R) w)
    · intro w
      exact ((SmoothFamily.translated_agrees Kr (-1) R (s, t)).2 w).trans
        (hR (s + (-1) * R) w)

end BoundaryStructure

section CompactSelected

variable {E : Type} [Fintype E]

variable {A B : StripData (sphereProductForm (Dart E))}

/-- The exact supplied selected compact members determine one whole
relative family. The original families and parameters remain explicit. -/
def selectedCompactRoundTrip (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters) :
    SmoothFamily (sphereProductForm (Dart E)) :=
  compactRoundTrip A (Qf.family.data bf) (Qr.family.data br)

/-- Literal original identity face, independent of any relation between
the two selected Hilbert parameters. -/
theorem selectedCompactRoundTrip_identity (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters) :
    (selectedCompactRoundTrip Qf Qr bf br).data 0 = ContinuationData.ofStripData A :=
  compactRoundTrip_identity A (Qf.family.data bf) (Qr.family.data br) le_rfl

/-- Both original endpoint collars persist at every nonnegative length. -/
theorem selectedCompactRoundTrip_ends (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters)
    {R : ℝ} (hR : 0 ≤ R) :
    ((selectedCompactRoundTrip Qf Qr bf br).data R).ExactOnStripData A (Iic (-R)) ∧
    ((selectedCompactRoundTrip Qf Qr bf br).data R).ExactOnStripData A (Ici (R + 1)) :=
  compactRoundTrip_ends A (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_negative bf) (Qr.family.exact_positive br) hR

/-- The selected forward datum, with its original parameter, occupies the
literal entering window. -/
theorem selectedCompactRoundTrip_forward (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters)
    {R s : ℝ} (hR : 1 ≤ R) (hs : s ≤ R) (t : ℝ) :
    AgreesAt ((selectedCompactRoundTrip Qf Qr bf br).data R) (Qf.family.data bf)
      (s, t) (s + R, t) :=
  compactRoundTrip_forward A B (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_positive bf) (Qr.family.exact_negative br) hR hs t

/-- The selected returning datum, with its original parameter, occupies
the literal leaving window. -/
theorem selectedCompactRoundTrip_reverse (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters)
    {R s : ℝ} (hR : 1 ≤ R) (hs : 1 - R ≤ s) (t : ℝ) :
    AgreesAt ((selectedCompactRoundTrip Qf Qr bf br).data R) (Qr.family.data br)
      (s, t) (s - R, t) :=
  compactRoundTrip_reverse A B (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_positive bf) (Qr.family.exact_negative br) hR hs t

/-- The complete central region is the same original middle endpoint. -/
theorem selectedCompactRoundTrip_middle (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : HilbertParameters)
    {R : ℝ} (hR : 1 ≤ R) :
    ((selectedCompactRoundTrip Qf Qr bf br).data R).ExactOnStripData B
      (Icc (1 - R) R) :=
  compactRoundTrip_middle A B (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_positive bf) (Qr.family.exact_negative br) hR

/-- Joint smoothness includes the homotopy parameter and the whole target. -/
theorem selectedCompactRoundTrip_jointSmooth_hamiltonian
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) :
    ContMDiff ((P).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × (Dart E → UnitSphere) ↦
        ((selectedCompactRoundTrip Qf Qr bf br).data q.1.1).hamiltonian (q.1.2, q.2)) :=
  (selectedCompactRoundTrip Qf Qr bf br).jointSmooth_hamiltonian

/-- The actual target endomorphism is jointly smooth at the same members. -/
theorem selectedCompactRoundTrip_jointSmooth_structure
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) :
    ContMDiff ((P).prod (sphereProductModel (Dart E)))
      (((sphereProductModel (Dart E))).prod 𝓘(ℝ, (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        (Dart E → EuclideanSpace ℝ (Fin 2)))) ∞
      (fun q : (ℝ × R2) × (Dart E → UnitSphere) ↦ TotalSpace.mk'
        ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
        (E := fun x : (Dart E → UnitSphere) ↦ TangentSpace (sphereProductModel (Dart E)) x →L[ℝ] TangentSpace (sphereProductModel (Dart E)) x) q.2
        (((selectedCompactRoundTrip Qf Qr bf br).data q.1.1).complexStructure.tangentEndomorphism
          (q.1.2, q.2))) :=
  (selectedCompactRoundTrip Qf Qr bf br).jointSmooth_structure

/-- The original shared lower boundary structure is retained for every
length and every pair of supplied selected parameters. -/
theorem selectedCompactRoundTrip_lower_boundary
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hA : ∀ x, A.complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (hB : ∀ x, B.complexStructure.tangentEndomorphism (0, x) = J.toEndomorphism x)
    (R s : ℝ) (x : (Dart E → UnitSphere)) :
    ((selectedCompactRoundTrip Qf Qr bf br).data R).complexStructure.tangentEndomorphism
      ((s, 0), x) = J.toEndomorphism x :=
  compactRoundTrip_boundary A (Qf.family.data bf) (Qr.family.data br) 0 J hA
    (Qf.lower_boundary_preserved J hA hB bf)
    (Qr.lower_boundary_preserved J hB hA br) R s x

/-- The original shared upper boundary structure is retained for every
length and every pair of supplied selected parameters. -/
theorem selectedCompactRoundTrip_upper_boundary
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hA : ∀ x, A.complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    (hB : ∀ x, B.complexStructure.tangentEndomorphism (1, x) = J.toEndomorphism x)
    (R s : ℝ) (x : (Dart E → UnitSphere)) :
    ((selectedCompactRoundTrip Qf Qr bf br).data R).complexStructure.tangentEndomorphism
      ((s, 1), x) = J.toEndomorphism x :=
  compactRoundTrip_boundary A (Qf.family.data bf) (Qr.family.data br) 1 J hA
    (Qf.upper_boundary_preserved J hA hB bf)
    (Qr.upper_boundary_preserved J hB hA br) R s x

/-- The entering translated windows recover precisely the original selected
member, with one explicit threshold for the entire bounded window. -/
theorem selectedCompactRoundTrip_forward_window
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (C : ℝ) {R : ℝ} (hR : max 1 (C + 1) ≤ R)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt ((selectedCompactRoundTrip Qf Qr bf br).data R) (Qf.family.data bf)
      (s - R, t) (s, t) :=
  compactRoundTrip_forward_window A B (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_positive bf) (Qr.family.exact_negative br) C hR hs t

/-- The leaving translated windows recover precisely the original selected
reverse member at the same explicit bounded-window threshold. -/
theorem selectedCompactRoundTrip_reverse_window
    (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (C : ℝ) {R : ℝ} (hR : max 1 (C + 1) ≤ R)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt ((selectedCompactRoundTrip Qf Qr bf br).data R) (Qr.family.data br)
      (s + R, t) (s, t) :=
  compactRoundTrip_reverse_window A B (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_positive bf) (Qr.family.exact_negative br) C hR hs t

end CompactSelected

end JainFirst.Pairwise.NativeRelativeContinuation

