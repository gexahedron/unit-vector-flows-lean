module

public import JainFirst.Floer.AffineMarginHamiltonianGluing
public import JainFirst.Floer.PolygonFamilyDifferentials
import all JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.Floer.SewingGaugeInverseFamilies
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing

/-! Smooth dependence of the one-edge strict-margin perturbation on the actual positive affine scale. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds

variable {p c : ℕ} (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)

private def spliceSlope (r : ℝ) : ℝ := 2 * r * inputGap d a / (inputGap d a + inputWidth e hc)

private def spliceIntercept (r : ℝ) : ℝ := finiteCoordinate d a - spliceSlope d e a hc r * finiteCoordinate e ⟨0,hc⟩

private theorem spliceSlope_eq (r : ℝ) (hr : 0 < r) :
    spliceSlope d e a hc r = (childAffine d e a hc r hr).scale :=
  (childAffine_scale_eq d e a hc r hr).symm

private def marginRootInverse (q : ℝ × ℂ) : ℂ := (outputFrame d).invFun q.2

private def marginChildInverse (q : ℝ × ℂ) : ℂ :=
  (outputFrame e).invFun (inverseAffineOnDisc (spliceSlope d e a hc q.1) (spliceIntercept d e a hc q.1) q.2)

private theorem marginChildInverse_eq (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    {z : ℂ} (hz : z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface) :
    marginChildInverse d e a hc (r,z) = (childGauge d e a hc r hr).invFun z := by
  let G := childGauge d e a hc r hr
  let F := childAffine d e a hc r hr
  let w := (outputFrame e).toFun (G.invFun z)
  let u := inverseCayley w
  have hsrc := mergedDomain_inv_mapsTo_child d e a hc r hr hr' hz
  obtain ⟨hwd,hwn⟩ := DomainTree.outputFrame_on_surface hsrc
  have hu : 0 ≤ u.im := inverseCayley_im_nonneg hwd hwn
  have hZ : z = cayley ((F.scale : ℂ) * u + (F.offset : ℂ)) := by
    calc
      z = G.toFun (G.invFun z) := (G.inverse.2 hz.1).symm
      _ = F.gauge.toFun w := rfl
      _ = cayley ((F.scale : ℂ) * u + (F.offset : ℂ)) := by
        have h := F.gauge_cayley hu
        rw [cayley_inverseCayley hwn] at h
        exact h
  have hIm : 0 ≤ ((F.scale : ℂ) * u + (F.offset : ℂ)).im := by
    simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg F.scale_pos.le hu
  have hupper : halfPlaneCoordinate z = (spliceSlope d e a hc r : ℂ) * halfPlaneCoordinate w +
      (spliceIntercept d e a hc r : ℂ) := by
    change inverseCayley z = _
    rw [hZ, inverseCayley_cayley hIm, spliceIntercept, spliceSlope_eq d e a hc r hr]
    rfl
  unfold marginChildInverse
  rw [affineInverse_eq (by rw [spliceSlope_eq d e a hc r hr]; exact F.scale_pos) hwn hupper]
  exact (outputFrame e).inverse.1 (G.mapsTo_closed_inv hz.1)

private theorem marginRootInverse_contDiffAt (r : ℝ) (z : ℂ) : ContDiffAt ℝ ∞ (marginRootInverse d) (r,z) := by
  unfold marginRootInverse
  simp only [DomainTree.outputFrame_invFun_eq]
  exact contDiffAt_const.mul contDiffAt_snd

private theorem marginChildInverse_contDiffAt {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (marginChildInverse d e a hc) (r,z) := by
  have hs : ContDiff ℝ ∞ (spliceSlope d e a hc) :=
    ((contDiff_const.mul contDiff_id).mul contDiff_const).div_const _
  have hb : ContDiff ℝ ∞ (spliceIntercept d e a hc) := contDiff_const.sub (hs.mul contDiff_const)
  have hpos : 0 < spliceSlope d e a hc r := by
    rw [spliceSlope_eq d e a hc r hr]
    exact (childAffine d e a hc r hr).scale_pos
  unfold marginChildInverse
  simp only [DomainTree.outputFrame_invFun_eq]
  exact contDiffAt_const.mul (affineInverse_contDiffAt hs.contDiffAt hb.contDiffAt hpos hz h1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {hp : 1 ≤ p}

/-- The additive sewn form as an actual family on positive scales. -/
def marginSewnHamiltonianFamily (R : AffineEndRadii d hp) (C : AffineEndRadii e hc)
    (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (r : ℝ) : ℂ → M → ℂ →L[ℝ] ℝ :=
  if hr : 0 < r then marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ else fun _ _ ↦ 0

/-- On the full positive family of punctured affine parents, the literal
prepared Hamiltonian coefficients are jointly smooth. -/
theorem marginSewnHamiltonianFamily_smooth (R : AffineEndRadii d hp) (C : AffineEndRadii e hc)
    (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × ℂ × M ↦ marginSewnHamiltonianFamily d e a hc R C P Q J hJ q.1 q.2.1 q.2.2 v)
      {q | ∃ (hr : 0 < q.1) (hr' : q.1 < 1 / 4),
        q.2.1 ∈ (mergedDomain d e a hc q.1 hr (hr'.trans (by norm_num))).surface} := by
  let S : Set (ℝ × ℂ) := {q | ∃ (hr : 0 < q.1) (hr' : q.1 < 1 / 4),
    q.2 ∈ (mergedDomain d e a hc q.1 hr (hr'.trans (by norm_num))).surface}
  have hRMap : MapsTo (marginRootInverse d) S d.surface := by
    rintro ⟨r,z⟩ ⟨hr,hr',hz⟩
    exact mergedDomain_inv_mapsTo_root d e a hc r hr hr' hz
  have hCMap : MapsTo (marginChildInverse d e a hc) S e.surface := by
    rintro ⟨r,z⟩ ⟨hr,hr',hz⟩
    rw [marginChildInverse_eq d e a hc r hr hr' hz]
    exact mergedDomain_inv_mapsTo_child d e a hc r hr hr' hz
  have hRm (q : ℝ × ℂ) (_ : q ∈ S) := marginRootInverse_contDiffAt d q.1 q.2
  have hCm (q : ℝ × ℂ) (hq : q ∈ S) : ContDiffAt ℝ ∞ (marginChildInverse d e a hc) q := by
    obtain ⟨hr,hr',hz⟩ := hq
    have h1 : q.2 ≠ 1 := by
      intro h
      exact hz.2 ⟨0, (mergedDomain_output d e a hc q.1 hr _).trans h.symm⟩
    exact marginChildInverse_contDiffAt d e a hc hr hz.1 h1
  have hR := polygonHamiltonian_pullbackFamily_smooth (R.polygonData P J hJ) hRm hRMap v
  have hC := polygonHamiltonian_pullbackFamily_smooth (C.polygonData Q J hJ) hCm hCMap v
  have hN := polygonHamiltonian_pullbackFamily_smooth (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a))
    hRm (fun _ h ↦ surface_subset_affineNeck d a (hRMap h)) v
  refine ((hR.add hC).sub hN).congr ?_
  rintro ⟨r,z,x⟩ hq
  obtain ⟨hr,hr',hz⟩ := hq
  change 0 < r at hr
  change r < 1 / 4 at hr'
  change z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface at hz
  let F := childGauge d e a hc r hr
  have hRoot : fderivWithin ℝ (outputFrame d).invFun closedDisc z = fderiv ℝ (fun w ↦ marginRootInverse d (r,w)) z :=
    discAutomorphism_fderivWithin_eq_formula (outputFrame d).symm (fun _ _ ↦ rfl) hz
      (((marginRootInverse_contDiffAt d r z).comp z ((contDiffAt_const (c := r)).prodMk contDiffAt_id)).differentiableAt (by simp))
  have hChild : fderivWithin ℝ F.invFun closedDisc z = fderiv ℝ (fun w ↦ marginChildInverse d e a hc (r,w)) z :=
    discAutomorphism_fderivWithin_eq_formula F.symm
      (fun _ hw ↦ (marginChildInverse_eq d e a hc r hr hr' hw).symm) hz
      (((hCm (r,z) ⟨hr,hr',hz⟩).comp z ((contDiffAt_const (c := r)).prodMk contDiffAt_id)).differentiableAt (by simp))
  simp only [marginSewnHamiltonianFamily, dite_eq_left hr, marginSewnHamiltonianForm, add_apply, sub_apply,
    sewingImageHamiltonianForm, ContinuousLinearMap.comp_apply, hRoot]
  have hVal : F.invFun z = marginChildInverse d e a hc (r,z) :=
    (marginChildInverse_eq d e a hc r hr hr' (z := z) hz).symm
  rw [hChild, hVal]
  rfl

/-- A positive sewing interval on which the prepared root cap covers the full outer cut. -/
def marginHamiltonianScale (d : Domain p) (a : Fin p) : ℝ :=
  min (1 / 4) (coordinatePadding (finiteCoordinate d) a / (6 * inputGap d a))

theorem marginHamiltonianScale_pos (d : Domain p) (a : Fin p) : 0 < marginHamiltonianScale d a := by
  have hP : 0 < coordinatePadding (finiteCoordinate d) a := by
    rw [coordinatePadding_finite]
    exact padding_pos d a
  exact lt_min (by norm_num) (div_pos hP (mul_pos (by norm_num) (inputGap_pos d a)))

/-- Choose actual prepared components for the repaired splice. They give
exact restrictions of the same jointly smooth sewn family on both cuts. -/
theorem exists_marginSewnHamiltonianFamily (P : Fin (p + 1) → StripData form)
    (Q : Fin (c + 1) → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hpair : Q 0 = P a.succ) :
    ∃ (R : AffineEndRadii d hp) (C : AffineEndRadii e hc),
      ∀ (r : ℝ) (hr : 0 < r), r < marginHamiltonianScale d a →
        (∀ z ∈ parentCutWithMargin d a r, ∀ (x : M) (v : ℂ),
          marginSewnHamiltonianFamily d e a hc R C P Q J hJ r ((outputFrame d).toFun z) x
            (fderivWithin ℝ (outputFrame d).toFun closedDisc z v) = (R.polygonData P J hJ).hamiltonianForm z x v) ∧
        (∀ z ∈ childCut d e a hc r hr, ∀ (x : M) (v : ℂ),
          marginSewnHamiltonianFamily d e a hc R C P Q J hJ r ((childGauge d e a hc r hr).toFun z) x
            (fderivWithin ℝ (childGauge d e a hc r hr).toFun closedDisc z v) = (C.polygonData Q J hJ).hamiltonianForm z x v) := by
  obtain ⟨R,C,hR,hC⟩ := exists_affineEndRadii_for_margin d e a hp hc
  refine ⟨R,C,fun r hr hlim ↦ ⟨?_,?_⟩⟩
  · intro z hz x v
    rw [marginSewnHamiltonianFamily, dite_eq_left hr]
    exact marginSewnHamiltonianForm_root d e a hc r hr (hlim.trans_le (min_le_left _ _)) R C P Q J hJ hpair hC hz x v
  · intro z hz x v
    rw [marginSewnHamiltonianFamily, dite_eq_left hr]
    apply marginSewnHamiltonianForm_child d e a hc r hr R C P Q J hJ _ hz x v
    have hlim' := hlim.trans_le (min_le_right (1 / 4)
      (coordinatePadding (finiteCoordinate d) a / (6 * inputGap d a)))
    have hrg := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) (inputGap_pos d a))).mp hlim'
    rw [outerRadius, innerRadius, ← coordinatePadding_finite]
    nlinarith only [hrg, hR]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
