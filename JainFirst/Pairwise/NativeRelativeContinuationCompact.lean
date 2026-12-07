module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactCore
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import Mathlib.Tactic.Linarith
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A relative round trip through two supplied continuation members

The two members may have been selected independently. Their Hamiltonians and
compatible structures are pasted by a fixed longitudinal smooth transition;
on the overlap of sufficiently separated collars both are literally the same
middle datum. A second compatible interpolation contracts this whole paste to
the original autonomous datum at parameter zero. No cancellation between the
selected perturbations, or symmetry of two independently chosen Cayley paths,
is assumed.

All nonnegative neck lengths occur. From length one onward, the entering and
leaving windows are the original selected members, and the middle window is
the original autonomous middle datum. The assertions concern equation data,
before compactness, regularity, or gluing of their solution spaces.
-/

@[expose] public noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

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

/-- The autonomous native datum retains the whole original target structure. -/
theorem ofStripData_structure (A : StripData form) (z : R2) (x : M) :
    (ContinuationData.ofStripData A).complexStructure.tangentEndomorphism (z, x) =
      A.complexStructure.tangentEndomorphism (z.2, x) := by
  simp only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk]

theorem agreesAt_of_exact {D : ContinuationData form} {A : StripData form}
    {U : Set ℝ} (h : D.ExactOnStripData A U) {s : ℝ} (hs : s ∈ U) (r t : ℝ) :
    AgreesAt D (ContinuationData.ofStripData A) (s, t) (r, t) :=
  ⟨h.hamiltonian s hs t, fun x ↦
    (h.complexStructure s hs t x).trans (ofStripData_structure A (r, t) x).symm⟩

private theorem continuationData_ext {D D' : ContinuationData form}
    (hH : D.hamiltonian = D'.hamiltonian)
    (hJ : D.complexStructure = D'.complexStructure) : D = D' := by
  cases D
  cases D'
  cases hH
  cases hJ
  rfl

theorem data_eq_of_agreesAt {D D' : ContinuationData form}
    (h : ∀ z, AgreesAt D D' z z) : D = D' := by
  apply continuationData_ext
  · ext q
    exact (h q.1).1 q.2
  · apply ContMDiffAlmostComplexStructureFamily.ext
    rintro ⟨z, x⟩ v
    rw [← ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply,
      ← ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
      ((h z).2 x)

variable [FiniteDimensional ℝ E]

/-- Paste the two original translated members with one fixed smooth switch. -/
def compactSplice (Kf Kr : ContinuationData form) : SmoothFamily form :=
  SmoothFamily.blend (SmoothFamily.translated Kf 1) (SmoothFamily.translated Kr (-1))
    (fun q ↦ q.2.1) (contDiff_fst.contMDiff.comp contMDiff_snd)

/-- Contract the entire pasted datum to the original autonomous datum. -/
def compactRoundTrip (A : StripData form) (Kf Kr : ContinuationData form) :
    SmoothFamily form :=
  SmoothFamily.blend (SmoothFamily.constant (ContinuationData.ofStripData A))
    (compactSplice Kf Kr) Prod.fst contMDiff_fst

/-- The parameter-zero face is literally the original identity datum. -/
theorem compactRoundTrip_identity (A : StripData form) (Kf Kr : ContinuationData form)
    {R : ℝ} (hR : R ≤ 0) :
    (compactRoundTrip A Kf Kr).data R = ContinuationData.ofStripData A := by
  apply data_eq_of_agreesAt
  intro z
  exact (SmoothFamily.blend_left _ _ _ _ hR).trans
    (SmoothFamily.constant_agrees _ R z)

/-- Beyond the contracting interval the entire equation is the same paste. -/
theorem compactRoundTrip_eq_splice (A : StripData form) (Kf Kr : ContinuationData form)
    {R : ℝ} (hR : 1 ≤ R) :
    (compactRoundTrip A Kf Kr).data R = (compactSplice Kf Kr).data R := by
  apply data_eq_of_agreesAt
  intro z
  exact SmoothFamily.blend_right _ _ _ _ hR

/-- The entering member is unchanged on its whole long entering window. -/
theorem compactRoundTrip_forward (A B : StripData form) (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    {R s : ℝ} (hR : 1 ≤ R) (hs : s ≤ R) (t : ℝ) :
    AgreesAt ((compactRoundTrip A Kf Kr).data R) Kf (s, t) (s + R, t) := by
  rw [compactRoundTrip_eq_splice A Kf Kr hR]
  have hF : AgreesAt ((SmoothFamily.translated Kf 1).data R) Kf
      (s, t) (s + R, t) := by
    simpa only [one_mul] using SmoothFamily.translated_agrees Kf 1 R (s, t)
  by_cases hs0 : s ≤ 0
  · exact (SmoothFamily.blend_left _ _ _ _ hs0).trans hF
  have hFp' := agreesAt_of_exact hFp (show s + R ∈ Ici (1 : ℝ) by
    change 1 ≤ s + R
    linarith) (s + R) t
  have hRn' := agreesAt_of_exact hRn (show s - R ∈ Iic (0 : ℝ) by
    change s - R ≤ 0
    linarith) (s + R) t
  have hKr : AgreesAt ((SmoothFamily.translated Kr (-1)).data R) Kr
      (s, t) (s - R, t) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using
      SmoothFamily.translated_agrees Kr (-1) R (s, t)
  exact SmoothFamily.blend_agrees _ _ _ _ Kf R (s, t) (s + R, t)
    hF (hKr.trans (hRn'.trans hFp'.symm))

/-- The returning member is unchanged on its whole long leaving window. -/
theorem compactRoundTrip_reverse (A B : StripData form) (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    {R s : ℝ} (hR : 1 ≤ R) (hs : 1 - R ≤ s) (t : ℝ) :
    AgreesAt ((compactRoundTrip A Kf Kr).data R) Kr (s, t) (s - R, t) := by
  rw [compactRoundTrip_eq_splice A Kf Kr hR]
  have hKr : AgreesAt ((SmoothFamily.translated Kr (-1)).data R) Kr
      (s, t) (s - R, t) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using
      SmoothFamily.translated_agrees Kr (-1) R (s, t)
  by_cases hs1 : 1 ≤ s
  · exact (SmoothFamily.blend_right _ _ _ _ hs1).trans hKr
  have hFp' := agreesAt_of_exact hFp (show s + R ∈ Ici (1 : ℝ) by
    change 1 ≤ s + R
    linarith) (s - R) t
  have hRn' := agreesAt_of_exact hRn (show s - R ∈ Iic (0 : ℝ) by
    change s - R ≤ 0
    linarith) (s - R) t
  have hF : AgreesAt ((SmoothFamily.translated Kf 1).data R) Kf
      (s, t) (s + R, t) := by
    simpa only [one_mul] using SmoothFamily.translated_agrees Kf 1 R (s, t)
  exact SmoothFamily.blend_agrees _ _ _ _ Kr R (s, t) (s - R, t)
    (hF.trans (hFp'.trans hRn'.symm)) hKr

/-- The central region is exactly the original middle datum, not a third
independently perturbed continuation equation. -/
theorem compactRoundTrip_middle (A B : StripData form) (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    {R : ℝ} (hR : 1 ≤ R) :
    ((compactRoundTrip A Kf Kr).data R).ExactOnStripData B (Icc (1 - R) R) := by
  have h (s : ℝ) (hs : s ∈ Icc (1 - R) R) (t : ℝ) :
      AgreesAt ((compactRoundTrip A Kf Kr).data R)
        (ContinuationData.ofStripData B) (s, t) (s, t) :=
    (compactRoundTrip_forward A B Kf Kr hFp hRn hR hs.2 t).trans
      (agreesAt_of_exact hFp (show s + R ∈ Ici (1 : ℝ) by
        change 1 ≤ s + R
        linarith [hs.1]) s t)
  exact ⟨fun s hs t ↦ (h s hs t).1, fun s hs t x ↦
    ((h s hs t).2 x).trans (ofStripData_structure B (s, t) x)⟩

/-- Both original autonomous ends are retained for every nonnegative
length, including the contraction from the identity. -/
theorem compactRoundTrip_ends (A : StripData form) (Kf Kr : ContinuationData form)
    (hFn : Kf.ExactOnStripData A (Iic 0))
    (hRp : Kr.ExactOnStripData A (Ici 1))
    {R : ℝ} (hR : 0 ≤ R) :
    ((compactRoundTrip A Kf Kr).data R).ExactOnStripData A (Iic (-R)) ∧
    ((compactRoundTrip A Kf Kr).data R).ExactOnStripData A (Ici (R + 1)) := by
  have hLeft (s : ℝ) (hs : s ≤ -R) (t : ℝ) :
      AgreesAt ((compactRoundTrip A Kf Kr).data R)
        (ContinuationData.ofStripData A) (s, t) (s, t) := by
    have hF : AgreesAt ((SmoothFamily.translated Kf 1).data R) Kf
        (s, t) (s + R, t) := by
      simpa only [one_mul] using SmoothFamily.translated_agrees Kf 1 R (s, t)
    have hSp : AgreesAt ((compactSplice Kf Kr).data R)
        (ContinuationData.ofStripData A) (s, t) (s, t) :=
      (SmoothFamily.blend_left _ _ _ _ (show s ≤ 0 by linarith)).trans
        (hF.trans (agreesAt_of_exact hFn (show s + R ∈ Iic (0 : ℝ) by
          change s + R ≤ 0
          linarith) s t))
    exact SmoothFamily.blend_agrees _ _ _ _ _ R (s, t) (s, t)
      (SmoothFamily.constant_agrees _ R (s, t)) hSp
  have hRight (s : ℝ) (hs : R + 1 ≤ s) (t : ℝ) :
      AgreesAt ((compactRoundTrip A Kf Kr).data R)
        (ContinuationData.ofStripData A) (s, t) (s, t) := by
    have hKr : AgreesAt ((SmoothFamily.translated Kr (-1)).data R) Kr
        (s, t) (s - R, t) := by
      simpa only [neg_one_mul, sub_eq_add_neg] using
        SmoothFamily.translated_agrees Kr (-1) R (s, t)
    have hSp : AgreesAt ((compactSplice Kf Kr).data R)
        (ContinuationData.ofStripData A) (s, t) (s, t) :=
      (SmoothFamily.blend_right _ _ _ _ (show 1 ≤ s by linarith)).trans
        (hKr.trans (agreesAt_of_exact hRp (show s - R ∈ Ici (1 : ℝ) by
          change 1 ≤ s - R
          linarith) s t))
    exact SmoothFamily.blend_agrees _ _ _ _ _ R (s, t) (s, t)
      (SmoothFamily.constant_agrees _ R (s, t)) hSp
  exact ⟨⟨fun s hs t ↦ (hLeft s hs t).1, fun s hs t x ↦
      ((hLeft s hs t).2 x).trans (ofStripData_structure A (s, t) x)⟩,
    ⟨fun s hs t ↦ (hRight s hs t).1, fun s hs t x ↦
      ((hRight s hs t).2 x).trans (ofStripData_structure A (s, t) x)⟩⟩

/-- Every bounded entering window is eventually literally the same
selected forward datum after the original translation. -/
theorem compactRoundTrip_forward_window (A B : StripData form)
    (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    (C : ℝ) {R : ℝ} (hR : max 1 (C + 1) ≤ R)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt ((compactRoundTrip A Kf Kr).data R) Kf (s - R, t) (s, t) := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRC : C + 1 ≤ R := (le_max_right _ _).trans hR
  have h := compactRoundTrip_forward A B Kf Kr hFp hRn hR1
    (s := s - R) (by linarith [hs.2]) t
  simpa only [sub_add_cancel] using h

/-- Every bounded leaving window is eventually literally the same
selected reverse datum after the original translation. -/
theorem compactRoundTrip_reverse_window (A B : StripData form)
    (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    (C : ℝ) {R : ℝ} (hR : max 1 (C + 1) ≤ R)
    {s : ℝ} (hs : s ∈ Icc (-C) C) (t : ℝ) :
    AgreesAt ((compactRoundTrip A Kf Kr).data R) Kr (s + R, t) (s, t) := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRC : C + 1 ≤ R := (le_max_right _ _).trans hR
  have h := compactRoundTrip_reverse A B Kf Kr hFp hRn hR1
    (s := s + R) (by linarith [hs.1]) t
  simpa only [add_sub_cancel_right] using h

end JainFirst.Pairwise.NativeRelativeContinuation

