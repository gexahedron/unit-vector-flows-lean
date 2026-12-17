module

public import JainFirst.Pairwise.NativePlanarProjection
public import JainFirst.Pairwise.NativeHorizontalConfinement
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain

/-!
# A uniform compact planar window for actual native Floer strips

The compact window is specified by the perturbation and boundary data,
before choosing a strip. Finitely many horizontal end heights suffice;
no list of connected complementary regions, reflection theorem, separate
maximum principle, or a-priori compact-image certificate is required.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff ComplexOrder

namespace JainFirst.Pairwise.NativeFloerConfinement

open Floer NativePlanarBarrier NativePlanarProjection NativeHorizontalConfinement

/-- The fixed compact planar window, chosen from the geometric data. -/
def window (R B : ℝ) : Set ℂ := {z | |z.re| ≤ R ∧ |z.im| ≤ B}

theorem isCompact_window (R B : ℝ) : IsCompact (window R B) := by
  have he : window R B = Icc (-R) R ×ℂ Icc (-B) B := by
    ext z
    simp [window, abs_le, Complex.mem_reProdIm]
  rw [he]
  exact isCompact_Icc.reProdIm isCompact_Icc

private def scaleMap (a : ℂ) (u : C(ChordInterval × ChordInterval, ℂ)) :
    C(ChordInterval × ChordInterval, ℂ) :=
  ⟨fun p ↦ a * u p, continuous_const.mul u.continuous⟩

private theorem rotated_re_le
    (u : C(ChordInterval × ChordInterval, ℂ)) (a : ℂ) (R : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, (a * u (chordStart, t)).re ≤ R)
    (hfinish : ∀ t, (a * u (chordFinish, t)).re ≤ R)
    (hbottom : ∀ s, R < (a * u (s, chordStart)).re → (a * u (s, chordStart)).im ∈ F)
    (htop : ∀ s, R < (a * u (s, chordFinish)).re → (a * u (s, chordFinish)).im ∈ F)
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → R < (a * complexStripMap u z).re →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, (a * u p).re ≤ R := by
  apply compactified_re_le (scaleMap a u) R F hstart hfinish hbottom htop
  intro z hz hR
  exact analyticAt_const.mul (hhol z hz hR)

/-- A compactified strip with horizontal ends and holomorphic exterior lies
in the preselected rectangle. The proof constructs and handles all exterior
regions, including the boundary-ray heights. -/
theorem compactified_mem_window
    (u : C(ChordInterval × ChordInterval, ℂ)) (R B : ℝ) (F : Finset ℝ)
    (hstart : ∀ t, u (chordStart, t) ∈ window R B)
    (hfinish : ∀ t, u (chordFinish, t) ∈ window R B)
    (hbottom : ∀ s, |(u (s, chordStart)).im| ≤ B ∧
      (R < |(u (s, chordStart)).re| → (u (s, chordStart)).im ∈ F))
    (htop : ∀ s, |(u (s, chordFinish)).im| ≤ B ∧
      (R < |(u (s, chordFinish)).re| → (u (s, chordFinish)).im ∈ F))
    (hhol : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → complexStripMap u z ∉ window R B →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, u p ∈ window R B := by
  have hr : ∀ p, (u p).re ≤ R := by
    apply compactified_re_le u R F
      (fun t ↦ (le_abs_self _).trans (hstart t).1)
      (fun t ↦ (le_abs_self _).trans (hfinish t).1)
      (fun s hs ↦ (hbottom s).2 (hs.trans_le (le_abs_self _)))
      (fun s hs ↦ (htop s).2 (hs.trans_le (le_abs_self _)))
    exact fun z hz hh ↦ hhol z hz (fun hw ↦ not_lt_of_ge ((le_abs_self _).trans hw.1) hh)
  have hl : ∀ p, -(u p).re ≤ R := by
    have hh := rotated_re_le u (-1) R (F.image Neg.neg)
      (fun t ↦ by simpa using (neg_le_abs _).trans (hstart t).1)
      (fun t ↦ by simpa using (neg_le_abs _).trans (hfinish t).1)
      (fun s hs ↦ by
        simp only [neg_mul, one_mul, Complex.neg_re] at hs
        simpa using Finset.mem_image_of_mem Neg.neg ((hbottom s).2 (hs.trans_le (neg_le_abs _))))
      (fun s hs ↦ by
        simp only [neg_mul, one_mul, Complex.neg_re] at hs
        simpa using Finset.mem_image_of_mem Neg.neg ((htop s).2 (hs.trans_le (neg_le_abs _))))
      (fun z hz hs ↦ hhol z hz (by
        simp only [neg_mul, one_mul, Complex.neg_re] at hs
        intro hw
        exact not_lt_of_ge ((neg_le_abs _).trans hw.1) hs))
    simpa using hh
  have ht : ∀ p, (u p).im ≤ B := by
    have hh := rotated_re_le u (-Complex.I) B ∅
      (fun t ↦ by simpa using (le_abs_self _).trans (hstart t).2)
      (fun t ↦ by simpa using (le_abs_self _).trans (hfinish t).2)
      (fun s hs ↦ by
        have hh : (u (s, chordStart)).im ≤ B := (le_abs_self _).trans (hbottom s).1
        have hx : B < (u (s, chordStart)).im := by simpa using hs
        exact False.elim (not_lt_of_ge hh hx))
      (fun s hs ↦ by
        have hh : (u (s, chordFinish)).im ≤ B := (le_abs_self _).trans (htop s).1
        have hx : B < (u (s, chordFinish)).im := by simpa using hs
        exact False.elim (not_lt_of_ge hh hx))
      (fun z hz hs ↦ hhol z hz (by
        have hx : B < (complexStripMap u z).im := by simpa using hs
        intro hw
        exact not_lt_of_ge ((le_abs_self _).trans hw.2) hx))
    simpa using hh
  have hb : ∀ p, -(u p).im ≤ B := by
    have hh := rotated_re_le u Complex.I B ∅
      (fun t ↦ by simpa using (neg_le_abs _).trans (hstart t).2)
      (fun t ↦ by simpa using (neg_le_abs _).trans (hfinish t).2)
      (fun s hs ↦ by
        have hh : -(u (s, chordStart)).im ≤ B := (neg_le_abs _).trans (hbottom s).1
        have hx : B < -(u (s, chordStart)).im := by simpa using hs
        exact False.elim (not_lt_of_ge hh hx))
      (fun s hs ↦ by
        have hh : -(u (s, chordFinish)).im ≤ B := (neg_le_abs _).trans (htop s).1
        have hx : B < -(u (s, chordFinish)).im := by simpa using hs
        exact False.elim (not_lt_of_ge hh hx))
      (fun z hz hs ↦ hhol z hz (by
        have hx : B < -(complexStripMap u z).im := by simpa using hs
        intro hw
        exact not_lt_of_ge ((neg_le_abs _).trans hw.2) hx))
    simpa using hh
  intro p
  exact ⟨abs_le.mpr ⟨neg_le.mp (hl p), hr p⟩, abs_le.mpr ⟨neg_le.mp (hb p), ht p⟩⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Uniform compact confinement for an actual native Floer strip. Every
premise is about the chosen ambient, boundary, asymptotic or perturbation
data. The compactified image bound is the conclusion. -/
theorem native_strip_mem_window
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    (R B : ℝ) (F : Finset ℝ)
    (hinput : ∀ t, π (input.val t) ∈ window R B)
    (houtput : ∀ t, π (output.val t) ∈ window R B)
    (hL₀ : ∀ x ∈ L₀, |(π x).im| ≤ B ∧ (R < |(π x).re| → (π x).im ∈ F))
    (hL₁ : ∀ x ∈ L₁, |(π x).im| ≤ B ∧ (R < |(π x).re| → (π x).im ∈ F))
    (hJ : ∀ (t : ℝ) (x : M), π x ∉ window R B → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∉ window R B →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0) :
    ∀ p, π (u.map p) ∈ window R B := by
  apply compactified_mem_window (projectedMap π u) R B F
  · intro t
    change π (u.map (chordStart, t)) ∈ window R B
    rw [u.atOutput]
    exact houtput t
  · intro t
    change π (u.map (chordFinish, t)) ∈ window R B
    rw [u.atInput]
    exact hinput t
  · exact fun s ↦ hL₀ _ (u.atLower s)
  · exact fun s ↦ hL₁ _ (u.atUpper s)
  · exact fun z hz hR ↦ projectedMap_analyticAt π u
      (isCompact_window R B).isClosed.isOpen_compl hJ hX hz hR

end JainFirst.Pairwise.NativeFloerConfinement
