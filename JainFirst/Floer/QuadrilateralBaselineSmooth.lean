module

public import JainFirst.Floer.QuadrilateralBaselineHamiltonians
public import JainFirst.Floer.QuadrilateralTransitionCoordinates
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.QuadrilateralBaselineHamiltonians
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripSmooth
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Joint smoothness of the centered baseline family. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.CayleyEnds

/-- The actual centered strip formula is jointly smooth at both boundary edges. -/
theorem centeredStrip_joint_contDiffAt (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ centeredStrip q.1 q.2.1 q.2.2) (c, ρ, p) := by
  let T := ℝ × ℝ × (ℝ × ℝ)
  let z : T := (c, ρ, p)
  let W : T → ℂ := fun q ↦ (q.1 : ℂ) + (q.2.1 : ℂ) * stripExp q.2.2.1 q.2.2.2
  have h₁ : ContDiff ℝ ∞ (fun q : T ↦ (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun q : T ↦ (q.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hBase : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ stripExp p.1 p.2) := by
    simpa only [add_zero] using UnaryStrip.contDiff_stripExp_shift 0
  have h₃ : ContDiff ℝ ∞ (fun q : T ↦ stripExp q.2.2.1 q.2.2.2) :=
    hBase.comp (contDiff_snd.comp contDiff_snd)
  have hW : ContDiffAt ℝ ∞ W z := (h₁.add (h₂.mul h₃)).contDiffAt
  have hIm : 0 ≤ (W z).im := by
    simpa only [W, z, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
      using mul_nonneg hρ.le (stripExp_im_nonneg hp)
  exact UnaryStrip.contDiffAt_complex_div (hW.sub contDiffAt_const) (hW.add contDiffAt_const)
    (add_I_ne_zero_of_im_nonneg hIm)

/-- A family of positive radii and smooth centers induces actual joint smooth end maps. -/
theorem centeredStrip_family_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set A} {c ρ : A → ℝ} (hc : ContDiffOn ℝ ∞ c U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hpos : ∀ x ∈ U, 0 < ρ x) (out : Bool) :
    ContDiffOn ℝ ∞ (fun p : A × (ℝ × ℝ) ↦ centeredStrip (c p.1) (ρ p.1) p.2)
      (U ×ˢ endHalfStrip out) := by
  intro p hp
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : A × (ℝ × ℝ) → A) (U ×ˢ endHalfStrip out) := contDiffOn_fst
  have h₁ := (hc.comp hfst (fun _ hq ↦ hq.1)) p hp
  have h₂ := (hρ.comp hfst (fun _ hq ↦ hq.1)) p hp
  have h₃ : ContDiffWithinAt ℝ ∞ (Prod.snd : A × (ℝ × ℝ) → ℝ × ℝ)
      (U ×ˢ endHalfStrip out) p := contDiffWithinAt_snd
  exact (centeredStrip_joint_contDiffAt (c p.1) (hpos p.1 hp.1) hp.2.2).comp_contDiffWithinAt p
    (h₁.prodMk (h₂.prodMk h₃))

end JainFirst.Floer.CayleyEnds

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set A} {d : A → NormalizedDomain 3}

theorem quadrilateralInputRadius_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p ↦ quadrilateralInputRadius (d p) ε) U := by
  have hs := (oneNodeNormalizedScale_family_contDiff hd).mul (contDiffOn_const (c := oneNodeCayleyGap))
  rw [show (fun p ↦ quadrilateralInputRadius (d p) ε) = fun p ↦
      ε * ((oneNodeNormalizedScale (d p) * oneNodeCayleyGap) *
        (oneNodeCayleyGap - (oneNodeNormalizedScale (d p) * oneNodeCayleyGap))) /
        (16 * oneNodeCayleyGap) by
    funext p
    rw [quadrilateralInputRadius, quadrilateralCayleyStep_eq]]
  exact (contDiffOn_const.mul (hs.mul (contDiffOn_const.sub hs))).div_const _

theorem quadrilateralCayleyCenter_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p ↦ quadrilateralCayleyCenter (d p) i) U := by
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun p ↦ a + quadrilateralCayleyStep (d p)) U
    simp only [quadrilateralCayleyStep_eq]
    exact contDiffOn_const.add ((oneNodeNormalizedScale_family_contDiff hd).mul contDiffOn_const)
  · exact contDiffOn_const

theorem quadrilateralCayleyRadius_family_contDiff
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) (ε : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p ↦ quadrilateralCayleyRadius (d p) ε i) U := by
  by_cases hi : i = 0
  · simpa only [quadrilateralCayleyRadius, hi, ite_true] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : A ↦ quadrilateralOutputRadius ε) U)
  · simpa only [quadrilateralCayleyRadius, hi, ite_false] using quadrilateralInputRadius_family_contDiff hd ε

private theorem capWeight_family_contDiffAt (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) {ε : ℝ} (hε : 0 < ε) (i : Fin 4)
    {q : A × ℂ} (hq : q.1 ∈ U) (hz : q.2 ∈ (d q.1).val.surface) :
    ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ capWeight (d p.1) ε i p.2) q := by
  let W : A × ℂ → ℂ := fun p ↦ halfPlaneCoordinate p.2 - (quadrilateralCayleyCenter (d p.1) i : ℂ)
  have hc := (quadrilateralCayleyCenter_family_contDiff hd i).contDiffAt (hU.mem_nhds hq)
  have hReal : ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ (quadrilateralCayleyCenter (d p.1) i : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q (hc.comp q contDiffAt_fst)
  have hW : ContDiffAt ℝ ∞ W q :=
    ((halfPlaneCoordinate_contDiffAt (output_ne_one (d q.1) hz)).comp q contDiffAt_snd).sub hReal
  apply capBump.contDiffAt.comp q
  by_cases hi : i = 0
  · have he : (fun p : A × ℂ ↦ capCoordinate (d p.1) ε i p.2) =
        fun p ↦ quadrilateralOutputRadius ε • (W p)⁻¹ := by
      funext p
      exact ite_eq_left hi
    rw [he]
    have hv := UnaryStrip.contDiffAt_complex_div (contDiffAt_const (c := (1 : ℂ))) hW
      (cayleyOffset_ne_zero (d q.1) i hz)
    simpa only [one_div] using hv.const_smul (quadrilateralOutputRadius ε)
  · have he : (fun p : A × ℂ ↦ capCoordinate (d p.1) ε i p.2) =
        fun p ↦ (quadrilateralInputRadius (d p.1) ε)⁻¹ • W p := by
      funext p
      exact ite_eq_right hi
    rw [he]
    have hR := (quadrilateralInputRadius_family_contDiff hd ε).contDiffAt (hU.mem_nhds hq)
    exact ((hR.comp q contDiffAt_fst).inv (quadrilateralInputRadius_pos (d q.1) hε).ne').smul hW

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem capCovector_family_smooth (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) {ε : ℝ} (hε : 0 < ε)
    (P : Fin 4 → StripData form) (i : Fin 4) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ capCovector (d p.1) ε P i p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let φ : (A × ℂ × M) → A × ℂ := fun p ↦ (p.1, p.2.1)
  let k : A × ℂ → ℝ × ℂ := fun p ↦ (quadrilateralCayleyCenter (d p.1) i, p.2)
  intro p hp
  have hφ : ContMDiffAt Q 𝓘(ℝ, A × ℂ) ∞ φ p :=
    contMDiffAt_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).contMDiffAt)
  have hM : ContMDiffAt Q I ∞ (fun p : A × ℂ × M ↦ p.2.2) p :=
    (contMDiff_snd.comp contMDiff_snd).contMDiffAt
  have hC := (quadrilateralCayleyCenter_family_contDiff hd i).contDiffAt (hU.mem_nhds hp.1)
  have hk : ContDiffAt ℝ ∞ k (φ p) := (hC.comp (φ p) contDiffAt_fst).prodMk contDiffAt_snd
  have h1 := output_ne_one (d p.1) hp.2
  have hW := cayleyOffset_ne_zero (d p.1) i hp.2
  have hT₀ := (centeredTime_joint_contDiffAt (quadrilateralCayleyCenter (d p.1) i) hp.2.1 h1 hW).comp (φ p) hk
  have hD₀ := (centeredTime_sourceDiff_contDiffAt (quadrilateralCayleyCenter (d p.1) i) hp.2.1 h1 hW v).comp (φ p) hk
  have hT := hT₀.contMDiffAt.comp p hφ
  have hH := (P i).hamiltonian.contMDiff.contMDiffAt.comp p (hT.prodMk hM)
  have hD := hD₀.contMDiffAt.comp p hφ
  have hB₀ := capWeight_family_contDiffAt hU hd hε i (q := φ p) hp.1 hp.2
  have hB := hB₀.contMDiffAt.comp p hφ
  exact ((hB.mul hH).mul hD).contMDiffWithinAt.congr_of_mem
    (fun _ _ ↦ by simp [capCovector, smul_eq_mul, Function.comp_def, φ, k]) hp

/-- The interior one-form is jointly smooth in the moving angle, source and target. -/
theorem quadrilateralBaselinePolygonData_family_smooth (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (P : Fin 4 → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (quadrilateralBaselinePolygonData (d p.1) ε hε hε₁ P J hJ).hamiltonianForm p.2.1 p.2.2 v)
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).val.surface} := by
  simp only [quadrilateralBaselinePolygonData_form, baselineForm, sum_apply]
  exact contMDiffOn_finsetSum fun i _ ↦ capCovector_family_smooth hU hd hε P i v

theorem quadrilateralBaselineEndChart_family_smooth
    (hd : ContDiffOn ℝ ∞ (fun p ↦ (d p).val.angle 2) U) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : A × (ℝ × ℝ) ↦ (quadrilateralCayleyEndChart (d p.1) ε hε hε₁ i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  apply (centeredStrip_family_contDiffOn (quadrilateralCayleyCenter_family_contDiff hd i)
    (quadrilateralCayleyRadius_family_contDiff hd ε i) (fun p _ ↦ cayleyRadius_pos (d p) hε i) _).congr
  intro p hp
  exact quadrilateralCayleyEndChart_apply (d p.1) ε hε hε₁ i hp.2.2

end JainFirst.NativeInterface.V2
