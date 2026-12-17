module

public import JainFirst.Floer.ContinuationEnds
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import all JainFirst.Floer.ContinuationCore

/-!
# One curvature allowance for compact families of native continuation data

A jointly `C¹` Hamiltonian family gives a jointly continuous actual length
derivative. Compact parameter and target sets therefore give a single bound,
including the parameterized strip moduli used for continuation homotopies.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {form : SmoothTwoForm I M}

/-- Partial length differentiation loses one derivative in a native family.
Only joint `C¹` regularity is needed for this continuity statement. -/
theorem ContinuationData.continuous_family_curvature (F : N → ContinuationData form)
    (hF : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun p : (N × (ℝ × ℝ)) × M ↦ (F p.1.1).hamiltonian (p.1.2, p.2))) :
    Continuous (fun p : (N × (ℝ × ℝ)) × M ↦ (F p.1.1).curvature p.1.2 p.2) := by
  have hK : ContMDiff ((J.prod I).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) (0 + 1)
      (uncurry fun (p : N × M) (z : ℝ × ℝ) ↦ (F p.1).hamiltonian (z, p.2)) :=
    hF.comp ((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk contMDiff_fst.snd)
  have hd : ContMDiff ((J.prod I).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ) 0
      (fun p : (N × M) × (ℝ × ℝ) ↦
        fderiv ℝ (fun z ↦ (F p.1.1).hamiltonian (z, p.1.2)) p.2) :=
    fun _ ↦ hK.contMDiffAt.fderiv_right le_rfl
  exact ((hd.comp ((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk
    contMDiff_fst.snd)).clm_apply (contMDiff_const (c := ((1 : ℝ), (0 : ℝ))))).continuous

/-- A single curvature allowance works throughout a compact parameter family
and a common compact target window. -/
theorem ContinuationData.exists_uniform_curvature_cost_bound
    (F : N → ContinuationData form)
    (hF : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun p : (N × (ℝ × ℝ)) × M ↦ (F p.1.1).hamiltonian (p.1.2, p.2)))
    {P : Set N} (hP : IsCompact P) {C : Set M} (hC : IsCompact C)
    {R : ℝ} {Hminus Hplus : N → ℝ → M → ℝ}
    (hends : ∀ r ∈ P, (F r).CylindricalEnds R (Hminus r) (Hplus r)) :
    ∃ B > (0 : ℝ), ∀ r ∈ P, ∀ v : ℝ × ℝ → M,
      (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip, |(F r).curvature z (v z)|) ≤ B := by
  have hcompact : IsCompact ((P ×ˢ (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) ×ˢ C) :=
    (hP.prod (isCompact_Icc.prod isCompact_Icc)).prod hC
  obtain ⟨A, hA⟩ := hcompact.exists_bound_of_continuousOn
    (ContinuationData.continuous_family_curvature F hF).continuousOn
  let Aplus := max A 0 + 1
  have hAplus : 0 < Aplus := by dsimp [Aplus]; positivity
  have hbound (r : N) (hr : r ∈ P) :
      ∀ z ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1,
        ∀ x ∈ C, |(F r).curvature z x| ≤ Aplus := by
    intro z hz x hx
    have h := hA ((r, z), x) ⟨⟨hr, hz⟩, hx⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left A 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨Aplus * (volume.real (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1) + 1), by positivity,
    fun r hr v hv ↦ ((F r).curvature_cost_le_of_bound (hends r hr) (hbound r hr) v hv).trans ?_⟩
  nlinarith

variable [FiniteDimensional ℝ E]

/-- The native energy bound is uniform through compact families, including a
continuation homotopy. The only remaining numerical input is the geometric area
limit; the curvature correction is constructed from the jointly smooth data. -/
theorem ContinuationData.exists_uniform_energy_bound_of_area_limit
    (F : N → ContinuationData form) (hω : form.IsNondegenerate)
    (hF : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun p : (N × (ℝ × ℝ)) × M ↦ (F p.1.1).hamiltonian (p.1.2, p.2)))
    {P : Set N} (hP : IsCompact P) {C : Set M} (hC : IsCompact C)
    {R : ℝ} {Hminus Hplus : N → ℝ → M → ℝ}
    (hends : ∀ r ∈ P, (F r).CylindricalEnds R (Hminus r) (Hplus r))
    (hHminus : ∀ r ∈ P, Continuous (uncurry (Hminus r)))
    (hHplus : ∀ r ∈ P, Continuous (uncurry (Hplus r))) :
    ∃ B > (0 : ℝ), ∀ r ∈ P,
      ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
        (u : ContinuationStrip (F r) lower upper input output),
      (∀ z ∈ openStrip, stripMap u.map z ∈ C) →
      ∀ {a b c d : ℕ → ℝ},
      Tendsto a atTop atBot → Tendsto b atTop atTop →
      Tendsto c atTop (𝓝 0) → Tendsto d atTop (𝓝 1) →
      (∀ n, a n ≤ b n) → (∀ n, 0 < c n) →
      (∀ n, c n ≤ d n) → (∀ n, d n < 1) →
      ∀ {A : ℝ}, Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
        continuationAreaDensity (form := form) u.map z) atTop (𝓝 A) →
      0 ≤ u.energy ∧
        u.energy ≤ A + continuationEndIntegral (Hplus r) input -
          continuationEndIntegral (Hminus r) output + B := by
  obtain ⟨B, hB, hcost⟩ := ContinuationData.exists_uniform_curvature_cost_bound F hF hP hC hends
  refine ⟨B, hB, fun r hr lower upper input output u hu a b c d ha hb hc hd
    hab hcpos hcd hdlt A hA ↦ ⟨u.energy_nonneg, ?_⟩⟩
  rw [u.energy_eq_of_area_limit hω (hends r hr) (hHminus r hr) (hHplus r hr)
    ha hb hc hd hab hcpos hcd hdlt hA]
  have hnorm := abs_integral_le_integral_abs (f := fun z ↦ (F r).curvature z (stripMap u.map z))
    (μ := (volume : Measure (ℝ × ℝ)).restrict openStrip)
  have hc := hcost r hr (stripMap u.map) hu
  linarith [neg_le_abs (∫ z in openStrip, (F r).curvature z (stripMap u.map z))]

end JainFirst.Floer
