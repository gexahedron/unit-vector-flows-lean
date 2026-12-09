module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartC1
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Actual blow-up scalings of domain-dependent continuation data

Both source coordinates of the compatible structure freeze at the chosen
attaching point. The scaled Hamiltonian vector field goes to zero in all
source and target derivatives. The exact equation of an original rescaled
map already has these coefficients; this does not assume the rescaled maps
have a convergent subsequence or that a limiting bubble exists.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)

section Coefficients

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint coefficient smoothness gives all-jets convergence under a
shrinking affine rescaling of the whole real source plane. An optional
scalar factor accounts for the scaling of the perturbing one-form. -/
theorem tendstoContDiffAt_continuationAffineRescale
    {A : R2 × V → F} {U : Set (R2 × V)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    {c : ℕ → R2} {c₀ : R2} (hc : Tendsto c atTop (𝓝 c₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (k : ℕ) (p : R2 × V)
    (hp : (c₀, p.2) ∈ U) :
    TendstoContDiffAt ℝ k (fun n (q : R2 × V) ↦ b (ε n) • A (c n + ε n • q.1, q.2))
      (fun q : R2 × V ↦ b 0 • A (c₀, q.2)) atTop p := by
  let g : (R2 × V) × (R2 × ℝ) → R2 × V :=
    fun q ↦ (q.2.1 + q.2.2 • q.1.1, q.1.2)
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_fst.comp contDiff_snd).add
      ((contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst))).prodMk
        (contDiff_snd.comp contDiff_fst)
  let W := g ⁻¹' U
  have hW : IsOpen W := hU.preimage hg.continuous
  have hF : ContDiffOn ℝ ∞ (fun q ↦ b q.2.2 • A (g q)) W :=
    (hb.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
      (hA.comp hg.contDiffOn (mapsTo_preimage _ _))
  have hpW : (p, (c₀, 0)) ∈ W := by simpa [W, g] using hp
  have hparam : Tendsto (fun q : ℕ × (R2 × V) ↦ (q.2, (c q.1, ε q.1)))
      (atTop ×ˢ 𝓝 p) (𝓝 (p, (c₀, 0))) :=
    tendsto_snd.prodMk_nhds ((hc.prodMk_nhds hε).comp tendsto_fst)
  refine tendstoContDiffAt_iff.2 fun j _ ↦ ?_
  have hcont := (hF.continuousOn_iteratedFDeriv_partial hW
    (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousAt (hW.mem_nhds hpW)
  simpa only [Function.comp_def, g, zero_smul, add_zero] using hcont.tendsto.comp hparam

end Coefficients

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "I" => 𝓘(ℝ, E)

local notation "Jchart" => TauCeti.Floer.almostComplexInChartAt I
local notation "Xchart" => form.hamiltonianVectorFieldInChartAt
local notation "H" => (fun w x ↦ D.hamiltonian (w, x))

/-- The actual, jointly length-and-time-dependent native chart structure
has the unperturbed frozen structure in every derivative at blow-up scale. -/
theorem tendstoContDiffAt_native_continuation_structure_rescaling
    (D : ContinuationData form) {c : ℕ → R2} {c₀ : R2} (hc : Tendsto c atTop (𝓝 c₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (a : M) (k : ℕ) (p : R2 × E)
    (hp : p.2 ∈ (chartAt E a).target) :
    TendstoContDiffAt ℝ k (fun n (q : R2 × E) ↦
      Jchart a D.targetStructure (c n + ε n • q.1, q.2))
      (fun q : R2 × E ↦ Jchart a D.targetStructure (c₀, q.2)) atTop p := by
  have hJ : ContDiffOn ℝ ∞ (Jchart a D.targetStructure) (univ ×ˢ (chartAt E a).target) :=
    JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a
  simpa only [one_smul] using tendstoContDiffAt_continuationAffineRescale
    (isOpen_univ.prod (chartAt E a).open_target) hJ
    (fun _ ↦ (1 : ℝ)) contDiff_const hc hε k p ⟨mem_univ _, hp⟩

/-- The actual native Hamiltonian vector field in the same chart tends to
zero after multiplication by the affine scale, in every derivative. -/
theorem tendstoContDiffAt_native_continuation_hamiltonian_rescaling
    (D : ContinuationData form) (hω : form.IsNondegenerate)
    {c : ℕ → R2} {c₀ : R2} (hc : Tendsto c atTop (𝓝 c₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (a : M) (k : ℕ) (p : R2 × E)
    (hp : p.2 ∈ (chartAt E a).target) :
    TendstoContDiffAt ℝ k (fun n (q : R2 × E) ↦
      ε n • Xchart a (fun w x ↦ D.hamiltonian (w, x)) (c n + ε n • q.1, q.2))
      (fun _ : R2 × E ↦ (0 : E)) atTop p := by
  have hH : ContMDiff ((S).prod I) 𝓘(ℝ) ((∞ : WithTop ℕ∞) + 1)
      (uncurry (fun w x ↦ D.hamiltonian (w, x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hX := JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (n := ∞) le_rfl hH a
  simpa only [id_eq, zero_smul] using tendstoContDiffAt_continuationAffineRescale
    (isOpen_univ.prod (chartAt E a).open_target) hX id contDiff_id hc hε k p ⟨mem_univ _, hp⟩

/-- The actual rescaled continuation map satisfies the exact scaled
coordinate equation at every interior original point in the target chart.
The statement allows signed scales, as needed at the upper boundary. -/
theorem ContinuationStrip.affineRescaled_chart_equation
    (u : ContinuationStrip D lower upper input output) (a : M)
    (c : R2) (ε : ℝ) (z : R2) (hz : c + ε • z ∈ openStrip)
    (huz : stripMap u.map (c + ε • z) ∈ (extChartAt I a).source) :
    let w := c + ε • z
    let v := extChartAt I a ∘ stripMap u.map ∘ (fun q : R2 ↦ c + ε • q)
    fderiv ℝ v z (0, 1) = Jchart a D.targetStructure (w, v z) (fderiv ℝ v z (1, 0)) +
      ε • Xchart a H (w, v z) := by
  let w := c + ε • z
  let φ : R2 → R2 := fun q ↦ c + ε • q
  let g := extChartAt I a ∘ stripMap u.map
  have hU : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hum := (u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt (hU.mem_nhds hz)
  have hud := hum.mdifferentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g w :=
    ((contMDiffOn_extChartAt (x := a)).contMDiffAt
      ((chartAt E a).open_source.mem_nhds (by rwa [← extChartAt_source I]))).comp w hum
      |>.contDiffAt.differentiableAt (by simp)
  have hφ : HasFDerivAt φ (ε • ContinuousLinearMap.id ℝ R2) z :=
    ((hasFDerivAt_id z).const_smul ε).const_add c
  have hder (v : R2) : fderiv ℝ (g ∘ φ) z v = ε • fderiv ℝ g w v := by
    rw [(hgd.hasFDerivAt.comp z hφ).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hX0 : form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0) (w, g w) = 0 := by
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
    simp
  have hOrig := form.fderiv_extChartAt_comp_stdComplexLineImag_sub hud huz
    (u.isComplexLinearMap_perturbedMFDeriv hz)
  change fderiv ℝ g w stdComplexLineImag - Xchart a H (w, g w) =
    Jchart a D.targetStructure (w, g w) (fderiv ℝ g w stdComplexLineReal -
      Xchart a (fun _ _ ↦ 0) (w, g w)) at hOrig
  rw [hX0, sub_zero, stdComplexLineReal_eq, stdComplexLineImag_eq] at hOrig
  have hOrig' := eq_add_of_sub_eq hOrig
  change fderiv ℝ (g ∘ φ) z (0, 1) =
    Jchart a D.targetStructure (w, g w) (fderiv ℝ (g ∘ φ) z (1, 0)) + ε • Xchart a H (w, g w)
  rw [hder (0, 1), hder (1, 0), hOrig', smul_add, map_smul]

/-- Any C¹ chart limit of actual affine rescalings solves the unperturbed
equation for the structure frozen at the original attaching source point.
Only the derivative and value limits themselves are inputs, not a
coefficient-limit or a limiting-equation hypothesis. -/
theorem continuationAffineRescaled_chart_limit_equation
    (hω : form.IsNondegenerate) (a : M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {c : ℕ → R2} {c₀ : R2} (hc : Tendsto c atTop (𝓝 c₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {z : R2}
    (hsource : ∀ᶠ n in atTop, c n + ε n • z ∈ openStrip)
    (hchart : ∀ᶠ n in atTop, stripMap (u n).map (c n + ε n • z) ∈ (extChartAt I a).source)
    {v : R2 → E} (hv : v z ∈ (chartAt E a).target)
    (hval : Tendsto (fun n ↦ extChartAt I a (stripMap (u n).map (c n + ε n • z)))
      atTop (𝓝 (v z)))
    (hder : Tendsto (fun n ↦ fderiv ℝ
      (extChartAt I a ∘ stripMap (u n).map ∘ (fun p : R2 ↦ c n + ε n • p)) z)
      atTop (𝓝 (fderiv ℝ v z))) :
    fderiv ℝ v z (0, 1) =
      Jchart a D.targetStructure (c₀, v z) (fderiv ℝ v z (1, 0)) := by
  let V (n : ℕ) := extChartAt I a ∘ stripMap (u n).map ∘ (fun p : R2 ↦ c n + ε n • p)
  let P (n : ℕ) := (c n + ε n • z, V n z)
  have hP : Tendsto P atTop (𝓝 (c₀, v z)) := by
    simpa only [P, V, comp_apply, zero_smul, add_zero] using
      (hc.add (hε.smul tendsto_const_nhds)).prodMk_nhds hval
  let W : Set (R2 × E) := univ ×ˢ (chartAt E a).target
  have hW : IsOpen W := isOpen_univ.prod (chartAt E a).open_target
  have hw : (c₀, v z) ∈ W := ⟨mem_univ _, hv⟩
  have hJ : ContDiffOn ℝ ∞ (Jchart a D.targetStructure) W :=
    JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a
  have hX : ContDiffOn ℝ 1 (Xchart a H) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (n := 1) (by simp)
      (D.hamiltonian.contMDiff.of_le (by simp)) a
  have hleft := ((ContinuousLinearMap.apply ℝ E ((0, 1) : R2)).continuous.tendsto _).comp hder
  have hfirst := ((ContinuousLinearMap.apply ℝ E ((1, 0) : R2)).continuous.tendsto _).comp hder
  have hJp := ((hJ.continuousOn.continuousAt (hW.mem_nhds hw)).tendsto).comp hP
  have hXp := ((hX.continuousOn.continuousAt (hW.mem_nhds hw)).tendsto).comp hP
  have happ : Continuous (fun q : (E →L[ℝ] E) × E ↦ q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hright := ((happ.tendsto _).comp (hJp.prodMk_nhds hfirst)).add (hε.smul hXp)
  have heq : ∀ᶠ n in atTop, fderiv ℝ (V n) z (0, 1) =
      Jchart a D.targetStructure (P n) (fderiv ℝ (V n) z (1, 0)) +
        ε n • Xchart a H (P n) := by
    filter_upwards [hsource, hchart] with n hn hn'
    exact (u n).affineRescaled_chart_equation a (c n) (ε n) z hn hn'
  apply tendsto_nhds_unique hleft
  change Tendsto (fun n ↦ fderiv ℝ (V n) z (0, 1)) atTop
    (𝓝 (Jchart a D.targetStructure (c₀, v z) (fderiv ℝ v z (1, 0))))
  simpa only [zero_smul, add_zero, ContinuousLinearMap.apply_apply, comp_apply] using
    hright.congr' (heq.mono fun _ hn ↦ hn.symm)

end JainFirst.Floer
