module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTails
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.StripGluingLp
public import JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Native.BlockG2NativeError
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-! The zeroth source of the actual non-solution cylindrical preglue.
Its physical germ is exactly an original shifted solution outside the
neck, so the offset really vanishes there. On the true neck it is measured
in the computed moving splice frame and the original fixed δ-weight.
The original target can be noncompact. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Window" => Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1)
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)
local instance offsetExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (A : StripData form)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)

omit [FiniteDimensional ℝ V] in
/-- The actual weighted residual is zero on both exteriors. Their germs
are the actual original solutions translated at the original clocks. -/
theorem chartPreglue_stripResidual_zero_off_window
    {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (R : ℝ)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (m : C(Square,M))
    (hMap : EqOn (stripMap m)
      (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) R)
      closedStrip)
    {z : Point} (hz : z ∈ openStrip) (hOut : 1 < |z.1|) : stripResidual A m z = 0 := by
  have hOpen : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hGerm (n : C(Square,M)) (h : stripMap m =ᶠ[𝓝 z] stripMap n) :
      (stripResidual A m z : E) = (stripResidual A n z : E) := by
    rw [stripResidual_eq_physicalSource A hZero,stripResidual_eq_physicalSource A hZero]
    simp only [physicalSource]
    rw [h.mfderiv_eq (I := 𝓘(ℝ,Point)) (I' := I),h.eq_of_nhds]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, tangentSpaceCast_self]
  rcases lt_abs.mp hOut with hR | hL
  · let n := (v.longitudinalShift (-R)).map
    have he : stripMap m =ᶠ[𝓝 z] stripMap n := by
      filter_upwards [hOpen,continuousAt_const.eventually_lt continuous_fst.continuousAt hR]
        with x hx hxR
      rw [hMap (Ioo_subset_Icc_self hx),StripGluing.chartPreglue_right _ _ _ hxR.le]
      simp only [n,Strip.longitudinalShift_map,stripMap_compactStripShift]
      exact congrArg (stripMap v.map) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
    exact (hGerm n he).trans ((v.longitudinalShift (-R)).equation z hz)
  · have hL' : z.1 < -1 := by linarith
    let n := (u.longitudinalShift R).map
    have he : stripMap m =ᶠ[𝓝 z] stripMap n := by
      filter_upwards [hOpen,continuous_fst.continuousAt.eventually_lt continuousAt_const hL']
        with x hx hxL
      rw [hMap (Ioo_subset_Icc_self hx),StripGluing.chartPreglue_left _ _ _ hxL.le]
      simp only [n,Strip.longitudinalShift_map,stripMap_compactStripShift]
      exact congrArg (stripMap u.map) (Prod.ext rfl (add_zero _))
    exact (hGerm n he).trans ((u.longitudinalShift R).equation z hz)

/-- The true nonzero source at zero displacement, using the inverse of
the zero fibre Jacobian of the actual splice chart on its real neck. -/
def movingWeightedOffset (q : Point → V) (G : Point → V →L[ℝ] V) (δ : ℝ) : Point → V :=
  Set.indicator Window fun z ↦ Real.exp (δ * |z.1|) • (G z).inverse (coordinateSource A ψ q z)

/-- A fixed-window bound on the actual source is a bound in its genuine
full-strip weighted L4 target, after passing through the same physical
splice frame. It has exactly the original weight, with no tail norm
supplied for the off-neck part: that part is identically zero. -/
theorem exists_movingWeightedOffset_target
    (q : Point → V) (G : Point → V →L[ℝ] V) {δ R C ε : ℝ}
    (hδ : 0 ≤ δ) (hR : 1 ≤ R) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hq : ContDiffOn ℝ ∞ q Wide) (hG : ContDiffOn ℝ ∞ G Wide)
    (hInv : ∀ z ∈ Window, (G z).IsInvertible)
    (hGNorm : ∀ z ∈ Window, ‖(G z).inverse‖ ≤ C)
    (hChart : MapsTo q Window ψ.target)
    (hSmall : ∀ z ∈ Window, Real.exp (δ*R) * ‖coordinateSource A ψ q z‖ ≤ ε) :
    ∃ offset : StripLp (E := V) 4,
      (offset : Point → V) =ᵐ[ν] movingWeightedOffset A ψ q G δ ∧
      ‖offset‖ ≤ C*ε*(2 : ℝ)^(1/4 : ℝ) := by
  have hWideOpen : IsOpen Wide := isOpen_Ioo.prod isOpen_Ioo
  have hWin : Window ⊆ Wide := fun _ hz ↦
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have hGInv : ContinuousOn (fun z ↦ (G z).inverse) Window := by
    intro z hz
    exact (((hG z (hWin hz)).contDiffAt (hWideOpen.mem_nhds (hWin hz))).clm_inverse
      (hInv z hz)).continuousAt.continuousWithinAt
  have hD := (hq.continuousOn_fderiv_of_isOpen hWideOpen (by simp)).mono hWin
  have hJ : ContinuousOn (fun z : Point ↦ cobordismFixedBoundary_endComplex A ψ (z.2,q z)) Window :=
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.comp
      (continuous_snd.continuousOn.prodMk (hq.continuousOn.mono hWin))
      (fun z hz ↦ ⟨mem_univ _,hChart hz⟩)
  have hSource : ContinuousOn (coordinateSource A ψ q) Window :=
    (hD.clm_apply continuousOn_const).add (hJ.clm_apply (hD.clm_apply continuousOn_const))
  have hWeight : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hMeas : MeasurableSet Window := measurableSet_Icc.prod measurableSet_Ioo
  have hf : AEStronglyMeasurable (movingWeightedOffset A ψ q G δ) TauCeti.StripSobolev.stripMeasure := by
    apply (aestronglyMeasurable_indicator_iff hMeas).mpr
    exact (hWeight.continuousOn.smul (hGInv.clm_apply hSource)).aestronglyMeasurable hMeas
  have hBound (z : Point) (_hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Width) :
      ‖movingWeightedOffset A ψ q G δ z‖ ≤ C*ε := by
    by_cases hz : z ∈ Window
    · rw [movingWeightedOffset,indicator_of_mem hz,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hw : Real.exp (δ*|z.1|) ≤ Real.exp (δ*R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((abs_le.mpr hz.1).trans hR) hδ)
      calc
        _ ≤ Real.exp (δ*|z.1|) * (C*‖coordinateSource A ψ q z‖) :=
          mul_le_mul_of_nonneg_left
            (((G z).inverse.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hGNorm z hz) (norm_nonneg _)))
            (Real.exp_nonneg _)
        _ = C*(Real.exp (δ*|z.1|)*‖coordinateSource A ψ q z‖) := by ring
        _ ≤ C*ε := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (hSmall z hz)) hC
    · rw [movingWeightedOffset,indicator_of_notMem hz,norm_zero]
      exact mul_nonneg hC hε
  have hSupp (z : Point) (_ : z ∈ (univ : Set ℝ) ×ˢ Width) (hz : 1 < |z.1|) :
      movingWeightedOffset A ψ q G δ z = 0 := by
    unfold movingWeightedOffset
    apply indicator_of_notMem
    intro hz'
    exact hz.not_ge (abs_le.mpr hz'.1)
  have h := StripGluing.exists_stripLp_of_neck_bound hf (mul_nonneg hC hε) hBound hSupp 4
  rw [Native.BlockG2.stripMeasure_eq_v2] at h
  simpa only [ENNReal.toReal_ofNat] using h

section ActualSplice

variable [FiniteDimensional ℝ E] {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- The nonzero zero-state offset of the genuine cylindrical section,
represented in its computed spliced moving frame and in the original
weighted target. At every physical neck point its integrand is the
ACTUAL residual, and the same completed representative is zero away
from that window. The exterior germ theorem proves the physical support
claim for the native compactified map. -/
theorem exists_actual_cylindricalSpliceOffset
    (ψE : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (R : ℝ) (hR : 1 ≤ R) (hδ : 0 ≤ δ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hBuffer : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      stripMap u.map (z+(R,0)) ∈ ψE.source ∧
      stripMap v.map (z-(R,0)) ∈ ψE.source ∧
      preglue (fun _ ↦ 0) (ψE ∘ stripMap u.map) (ψE ∘ stripMap v.map) R z ∈ ψE.target)
    (hG : ContDiffOn ℝ ∞ (DirectSplice.movingFrame ψE S T eL eR R) Wide)
    (hInv : ∀ z ∈ Window, (DirectSplice.movingFrame ψE S T eL eR R z).IsInvertible)
    (hNorm : ∀ z ∈ Window, ‖(DirectSplice.movingFrame ψE S T eL eR R z).inverse‖ ≤ C)
    (hSmall : ∀ z ∈ Window, Real.exp (δ*R) * ‖coordinateSource A ψE
      (preglue (fun _ ↦ 0) (ψE ∘ stripMap u.map) (ψE ∘ stripMap v.map) R) z‖ ≤ ε) :
    let G := DirectSplice.movingFrame ψE S T eL eR R
    let w := StripGluing.chartPreglue ψE.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) R
    ∃ offset : StripLp (E := E) 4,
      (∀ᵐ z ∂ν, z ∈ Window → ∃ hSrc : w z ∈ ψE.source,
        offset z = Real.exp (δ*|z.1|) • (G z).inverse
          (partialChartFrame ψE (w z) hSrc (physicalSource A w z))) ∧
      (∀ᵐ z ∂ν, z ∉ Window → offset z = 0) ∧
      ‖offset‖ ≤ C*ε*(2 : ℝ)^(1/4 : ℝ) := by
  intro G w
  let q := preglue (fun _ ↦ 0) (ψE ∘ stripMap u.map) (ψE ∘ stripMap v.map) R
  have hWide : Wide ⊆ Icc (-2 : ℝ) 2 ×ˢ Width :=
    fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hWin : Window ⊆ Wide := fun _ hz ↦
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have huR : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ stripMap u.map (z+(R,0))) Wide :=
    u.smooth.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change (z+(R,0)).2 ∈ Icc (0 : ℝ) 1
        change z.2 + 0 ∈ Icc (0 : ℝ) 1
        rw [add_zero]
        exact Ioo_subset_Icc_self hz.2)
  have hvR : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ stripMap v.map (z-(R,0))) Wide :=
    v.smooth.comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change (z-(R,0)).2 ∈ Icc (0 : ℝ) 1
        change z.2 - 0 ∈ Icc (0 : ℝ) 1
        rw [sub_zero]
        exact Ioo_subset_Icc_self hz.2)
  have hL := (ψE.contMDiffOn.comp huR (fun z hz ↦ (hBuffer z (hWide hz)).1)).contDiffOn
  have hR' := (ψE.contMDiffOn.comp hvR (fun z hz ↦ (hBuffer z (hWide hz)).2.1)).contDiffOn
  have hq : ContDiffOn ℝ ∞ q Wide := by
    have hh := ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul hL).add
      ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul hR')
    apply hh.congr
    intro z _
    change q z = pregluingCutoff z.1 • ψE (stripMap u.map (z+(R,0))) +
      pregluingCutoff (-z.1) • ψE (stripMap v.map (z-(R,0)))
    have hz := preglue_sub (fun _ ↦ (0 : E)) (ψE ∘ stripMap u.map) (ψE ∘ stripMap v.map) R z
    simpa only [q, sub_zero, Function.comp_apply] using hz
  obtain ⟨offset,hOffset,hBound⟩ := exists_movingWeightedOffset_target A ψE q G
    hδ hR hC hε hq hG hInv hNorm (fun z hz ↦ (hBuffer z (hWide (hWin hz))).2.2) hSmall
  refine ⟨offset,?_,?_,hBound⟩
  · filter_upwards [hOffset] with z hz hWinz
    obtain ⟨hSrc,hRead⟩ := actual_chartPreglue_source_readout A ψE u v R hBuffer hWinz
    refine ⟨hSrc,?_⟩
    rw [hz,movingWeightedOffset,indicator_of_mem hWinz,hRead]
  · filter_upwards [hOffset] with z hz hOut
    rw [hz,movingWeightedOffset,indicator_of_notMem hOut]

end ActualSplice

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.chartPreglue_stripResidual_zero_off_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.chartPreglue_stripResidual_zero_off_window

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.exists_movingWeightedOffset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.exists_movingWeightedOffset_target

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.exists_actual_cylindricalSpliceOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual.exists_actual_cylindricalSpliceOffset
