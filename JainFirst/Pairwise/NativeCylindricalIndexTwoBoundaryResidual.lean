module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPreglue
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.StripGluingSmooth
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Original time-dependent source residual on the fixed cylindrical neck

All target geometry below is local. No CompactSpace ambient, global
Hamiltonian flow, autonomous-J replacement or newly selected weight is
used. The component maps are the literal native levels; their retained
end estimates can be inserted at the original rate. The actual source
residual is read in its computed spatial frame, not an assumed model
operator. These pointwise fixed-window primitives are not yet a full
weighted completed-section gluing theorem or a collar construction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Window" => Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (A : StripData form)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)

/-- The actual zero-H physical CR source, before choosing a chart frame.
The original almost complex structure is evaluated at the actual time
and actual target point. -/
def physicalSource (w : Point → M) (z : Point) : TangentSpace I (w z) :=
  mfderiv 𝓘(ℝ,Point) I w z ds +
    A.complexStructure.tangentEndomorphism (z.2,w z) (mfderiv 𝓘(ℝ,Point) I w z dt)

/-- For the actual zero-H member this is literally its native residual,
not a different homogeneous equation chosen as a model. -/
theorem stripResidual_eq_physicalSource
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (m : C(ChordInterval × ChordInterval,M)) (z : Point) :
    stripResidual A m z = physicalSource A (stripMap m) z := by
  simp only [stripResidual,physicalSource,stripTimeDerivative,
    show (fun x ↦ A.hamiltonian (z.2,x)) = fun _ ↦ 0 from funext (hZero z.2),
    SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero]

/-- Read the same original time-dependent equation in the fixed chart.
This is not a frozen-J source. -/
def coordinateSource (q : Point → V) (z : Point) : V :=
  fderiv ℝ q z ds +
    cobordismFixedBoundary_endComplex A ψ (z.2,q z) (fderiv ℝ q z dt)

/-- Exact moving-frame identity on a genuine chart realization. The
actual derivative of the physical inverse chart reads precisely the
coordinate source of the original datum. No invertibility or residual
identity is an independently supplied geometric assumption. -/
theorem physicalSource_readout (q : Point → V) {z : Point}
    (hq : DifferentiableAt ℝ q z) (hTarget : q z ∈ ψ.target) :
    let w := ψ.symm ∘ q
    partialChartFrame ψ (w z) (ψ.toPartialEquiv.map_target hTarget)
      (physicalSource A w z) = coordinateSource A ψ q z := by
  intro w
  have hw : MDifferentiableAt 𝓘(ℝ,Point) I w z :=
    (ψ.symm.mdifferentiableAt (by simp) hTarget).comp z hq.mdifferentiableAt
  have hNear : ∀ᶠ x in 𝓝 z, q x ∈ ψ.target :=
    hq.continuousAt.eventually (ψ.open_target.mem_nhds hTarget)
  have hRead : ψ ∘ w =ᶠ[𝓝 z] q := by
    filter_upwards [hNear] with x hx
    exact ψ.toPartialEquiv.right_inv hx
  have hSrc : w z ∈ ψ.source := ψ.toPartialEquiv.map_target hTarget
  let B := partialChartFrame ψ (w z) hSrc
  have hDeriv (a : Point) : B (mfderiv 𝓘(ℝ,Point) I w z a) = fderiv ℝ q z a := by
    have hcomp := mfderiv_comp z (ψ.mdifferentiableAt (by simp) hSrc) hw
    have hEq : mfderiv 𝓘(ℝ,Point) 𝓘(ℝ,V) (ψ ∘ w) z = fderiv ℝ q z := by
      rw [mfderiv_eq_fderiv]
      exact hRead.fderiv_eq
    have h := DFunLike.congr_fun (hEq.symm.trans hcomp) a
    erw [← partialChartFrame_toContinuousLinearMap ψ (w z) hSrc] at h
    exact h.symm
  have hJ (a : TangentSpace I (w z)) :
      B (A.complexStructure.tangentEndomorphism (z.2,w z) a) =
        cobordismFixedBoundary_endComplex A ψ (z.2,q z) (B a) := by
    have h := cobordismFixedBoundary_endComplex_derivative ψ z.2 hSrc a (A := A)
    erw [← partialChartFrame_toContinuousLinearMap ψ (w z) hSrc] at h
    have hReadAt : ψ (w z) = q z := hRead.eq_of_nhds
    calc
      B (A.complexStructure.tangentEndomorphism (z.2,w z) a) =
          cobordismFixedBoundary_endComplex A ψ (z.2,ψ (w z)) (B a) := h.symm
      _ = cobordismFixedBoundary_endComplex A ψ (z.2,q z) (B a) :=
        congrArg (fun y : V ↦ cobordismFixedBoundary_endComplex A ψ (z.2,y) (B a)) hReadAt
  change B (physicalSource A w z) = _
  rw [physicalSource,map_add,hJ,hDeriv,hDeriv]
  rfl

/-- The actual smooth native pair is used on a fixed buffered neck.
Whenever the direct interpolation remains in the chosen chart, its
physical source has exactly the computed time-dependent coordinate
source. The chart-source proof is produced, not assumed for the preglue. -/
theorem actual_chartPreglue_source_readout {L₀ L₁ : Set M}
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (R : ℝ)
    (hBuffer : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      stripMap u.map (z + (R,0)) ∈ ψ.source ∧
      stripMap v.map (z - (R,0)) ∈ ψ.source ∧
      preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R z ∈ ψ.target)
    {z : Point} (hz : z ∈ Window) :
    let q := preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
    let w := StripGluing.chartPreglue ψ.toOpenPartialHomeomorph (stripMap u.map) (stripMap v.map) R
    ∃ hSource : w z ∈ ψ.source,
      partialChartFrame ψ (w z) hSource (physicalSource A w z) = coordinateSource A ψ q z := by
  intro q w
  let B : Set Point := Icc (-2 : ℝ) 2 ×ˢ Width
  let U : Set Point := Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
  have hUO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUB : U ⊆ B := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hzU : z ∈ U := ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have hNear : U ∈ 𝓝 z := hUO.mem_nhds hzU
  have huR : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z ↦ stripMap u.map (z + (R,0))) B :=
    u.smooth.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun x hx ↦ by
        change (x + (R,0)).2 ∈ Width
        simpa only [Prod.snd_add,add_zero] using (show x.2 ∈ Width from hx.2))
  have hvR : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z ↦ stripMap v.map (z - (R,0))) B :=
    v.smooth.comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun x hx ↦ by
        change (x - (R,0)).2 ∈ Width
        simpa only [Prod.snd_sub,sub_zero] using (show x.2 ∈ Width from hx.2))
  have hL := (ψ.contMDiffOn.comp huR (fun z hz ↦ (hBuffer z hz).1)).contDiffOn
  have hR := (ψ.contMDiffOn.comp hvR (fun z hz ↦ (hBuffer z hz).2.1)).contDiffOn
  have hq : ContDiffOn ℝ ∞ q B := by
    have hBlend := ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul hL).add
      ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul hR)
    refine hBlend.congr ?_
    intro x _
    change preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R x =
      pregluingCutoff x.1 • ψ (stripMap u.map (x + (R,0))) +
        pregluingCutoff (-x.1) • ψ (stripMap v.map (x - (R,0)))
    simp only [preglue, Function.comp_apply, sub_zero, zero_add]
  have hd : DifferentiableAt ℝ q z :=
    ((hq.mono hUB).contDiffAt hNear).differentiableAt (by simp)
  have hT : q z ∈ ψ.target := (hBuffer z (hUB hzU)).2.2
  have hEq : w =ᶠ[𝓝 z] ψ.symm ∘ q := by
    filter_upwards [hNear] with x hx
    exact StripGluing.chartPreglue_eq_inverse _ _ _
      (hBuffer x (hUB hx)).1 (hBuffer x (hUB hx)).2.1
  have hAt : w z = (ψ.symm ∘ q) z := hEq.eq_of_nhds
  have hSource : w z ∈ ψ.source := by
    rw [hAt]
    exact ψ.toPartialEquiv.map_target hT
  refine ⟨hSource,?_⟩
  let read (p : M) (hp : p ∈ ψ.source) (D : Point →L[ℝ] E) : V :=
    let ds' : TangentSpace I p := D ds
    let dt' : TangentSpace I p := D dt
    let jdt : TangentSpace I p := A.complexStructure.tangentEndomorphism (z.2,p) dt'
    partialChartFrame ψ p hp (ds' + jdt)
  have read_congr (p p' : M) (h : p = p') (hp : p ∈ ψ.source) (hp' : p' ∈ ψ.source)
      (D : Point →L[ℝ] E) : read p hp D = read p' hp' D := by
    subst p'
    rfl
  have hD : @Eq (Point →L[ℝ] E)
      (mfderiv 𝓘(ℝ,Point) I w z) (mfderiv 𝓘(ℝ,Point) I (ψ.symm ∘ q) z) := by
    apply ContinuousLinearMap.ext
    intro a
    exact DFunLike.congr_fun (hEq.mfderiv_eq (I := 𝓘(ℝ,Point)) (I' := I)) a
  change read (w z) hSource (mfderiv 𝓘(ℝ,Point) I w z) = coordinateSource A ψ q z
  calc
    _ = read ((ψ.symm ∘ q) z) (ψ.toPartialEquiv.map_target hT) (mfderiv 𝓘(ℝ,Point) I w z) :=
      read_congr _ _ hAt _ _ _
    _ = read ((ψ.symm ∘ q) z) (ψ.toPartialEquiv.map_target hT)
        (mfderiv 𝓘(ℝ,Point) I (ψ.symm ∘ q) z) :=
      congrArg (read _ _) hD
    _ = _ := physicalSource_readout A ψ q hd hT

/-- The original coordinate structure is uniformly bounded on one fixed
small target ball and the full closed transverse interval. The compact
set here is a local coordinate product, not the noncompact target. -/
theorem exists_original_endComplex_uniform_bound (hZero : (0 : V) ∈ ψ.target) :
    ∃ r > (0 : ℝ), ∃ M > (0 : ℝ),
      closedBall (0 : V) r ⊆ ψ.target ∧
      ∀ t ∈ Width, ∀ x ∈ closedBall (0 : V) r,
        ‖cobordismFixedBoundary_endComplex A ψ (t,x)‖ ≤ M := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hZero)
  have hClosed : closedBall (0 : V) (r/2) ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hBall
  let K := Width ×ˢ closedBall (0 : V) (r/2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hSub : K ⊆ (univ : Set ℝ) ×ˢ ψ.target :=
    fun _ hz ↦ ⟨mem_univ _,hClosed hz.2⟩
  obtain ⟨M,hM⟩ := hK.bddAbove_image
    (((contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.mono hSub).norm)
  refine ⟨r/2,half_pos hr,max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hClosed,?_⟩
  intro t ht x hx
  exact (hM (mem_image_of_mem _ ⟨ht,hx⟩)).trans (le_max_left _ _)

/-- The literal original levels give the required first-jet decay of the
actual chart interpolation on the fixed neck. The supplied κ is kept;
this statement does not select a smaller rate or another weight. -/
theorem coordinate_C1_of_original_tails {L₀ L₁ : Set M}
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) {κ K : ℝ}
    (hκ : 0 < κ) (hK : 0 < K)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width, stripMap u.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap u.map (s,t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s,t)‖ ≤ K * Real.exp (-(κ*s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Width, stripMap v.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap v.map (s,t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v.map) closedStrip (s,t)‖ ≤ K * Real.exp (κ*s)) :
    let q := fun R ↦ preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
    ∃ B > 0, ∀ᶠ R in atTop, ∀ z ∈ Window,
      ‖q R z‖ + ‖fderiv ℝ (q R) z‖ ≤ B * Real.exp (-(κ*R)) := by
  intro q
  have hstrip : closedStrip = (univ : Set ℝ) ×ˢ Width := by ext z; simp
  have hdu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ψ ∘ stripMap u.map) (univ ×ˢ Width) (s,t) ∧
      ‖(ψ ∘ stripMap u.map) (s,t)‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap u.map) (univ ×ˢ Width) (s,t)‖ ≤ K * Real.exp (-(κ*s)) := by
    filter_upwards [hu] with s hs t ht
    refine ⟨?_,by simpa only [Function.comp_apply,← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using u.smooth.mdifferentiableOn (by simp) (s,t) ht
  have hdv : ∀ᶠ s in atBot, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ψ ∘ stripMap v.map) (univ ×ˢ Width) (s,t) ∧
      ‖(ψ ∘ stripMap v.map) (s,t)‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v.map) (univ ×ˢ Width) (s,t)‖ ≤ K * Real.exp (κ*s) := by
    filter_upwards [hv] with s hs t ht
    refine ⟨?_,by simpa only [Function.comp_apply,← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using v.smooth.mdifferentiableOn (by simp) (s,t) ht
  exact JainFirst.Native.BlockG2.preglue_C1_of_within_tails hK hκ hdu hdv

/-- Pointwise source control in the actual chart, with no autonomous
structure assumption. The norm is the exact coordinate-frame norm. -/
theorem norm_coordinateSource_le (q : Point → V) (z : Point) {M : ℝ}
    (hM : 0 ≤ M) (hJ : ‖cobordismFixedBoundary_endComplex A ψ (z.2,q z)‖ ≤ M) :
    ‖coordinateSource A ψ q z‖ ≤ (1+M) * ‖fderiv ℝ q z‖ := by
  have hs : ‖fderiv ℝ q z ds‖ ≤ ‖fderiv ℝ q z‖ := by
    simpa using (fderiv ℝ q z).le_opNorm ds
  have ht : ‖fderiv ℝ q z dt‖ ≤ ‖fderiv ℝ q z‖ := by
    simpa using (fderiv ℝ q z).le_opNorm dt
  calc
    _ ≤ ‖fderiv ℝ q z ds‖ +
        ‖cobordismFixedBoundary_endComplex A ψ (z.2,q z) (fderiv ℝ q z dt)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ q z‖ + M * ‖fderiv ℝ q z‖ :=
      add_le_add hs (((cobordismFixedBoundary_endComplex A ψ (z.2,q z)).le_opNorm _).trans
        (mul_le_mul hJ ht (norm_nonneg _) hM))
    _ = _ := by ring

/-- The original retained weight δ is not replaced. A fixed-neck source
estimate at rate κ gives the explicit δ-weighted decay rate κ−δ. This is
pointwise control of the actual source, not a completed-operator bound. -/
theorem weighted_coordinateSource_le (q : Point → V) (z : Point)
    {δ κ R B M : ℝ} (hM : 0 ≤ M)
    (hJ : ‖cobordismFixedBoundary_endComplex A ψ (z.2,q z)‖ ≤ M)
    (hSize : ‖q z‖ + ‖fderiv ℝ q z‖ ≤ B * Real.exp (-(κ*R))) :
    Real.exp (δ*R) * ‖coordinateSource A ψ q z‖ ≤
      ((1+M)*B) * Real.exp (-((κ-δ)*R)) := by
  have hD : ‖fderiv ℝ q z‖ ≤ B * Real.exp (-(κ*R)) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hSize
  have h := (norm_coordinateSource_le A ψ q z hM hJ).trans
    (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 1+M))
  calc
    _ ≤ Real.exp (δ*R) * ((1+M) * (B * Real.exp (-(κ*R)))) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      rw [show -((κ-δ)*R) = δ*R + -(κ*R) by ring,Real.exp_add]
      ring

/-- Actual original native-end estimates in the chosen fixed chart
make the fixed-neck source small after inserting the UNCHANGED δ-weight.
Only the coordinate window is compact; the target may remain noncompact.
The premise κ>δ is retained literally, not obtained by replacing δ. -/
theorem eventually_weighted_source_small_of_original_tails {L₀ L₁ : Set M}
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) {κ K δ : ℝ}
    (hκ : 0 < κ) (hK : 0 < K) (hδκ : δ < κ) (hZero : (0 : V) ∈ ψ.target)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width, stripMap u.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap u.map (s,t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s,t)‖ ≤ K * Real.exp (-(κ*s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Width, stripMap v.map (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap v.map (s,t))‖ +
        ‖fderivWithin ℝ (ψ ∘ stripMap v.map) closedStrip (s,t)‖ ≤ K * Real.exp (κ*s))
    {ε : ℝ} (hε : 0 < ε) :
    let q := fun R ↦ preglue (fun _ ↦ 0) (ψ ∘ stripMap u.map) (ψ ∘ stripMap v.map) R
    ∀ᶠ R in atTop, ∀ z ∈ Window,
      Real.exp (δ*R) * ‖coordinateSource A ψ (q R) z‖ < ε := by
  intro q
  obtain ⟨r,hr,M,hM,-,hBound⟩ := exists_original_endComplex_uniform_bound A ψ hZero
  obtain ⟨B,hB,hSize⟩ := coordinate_C1_of_original_tails A ψ u v hκ hK hu hv
  have hExp : Tendsto (fun R : ℝ ↦ B * Real.exp (-(κ*R))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul B
  have hWeighted : Tendsto (fun R : ℝ ↦ ((1+M)*B) * Real.exp (-((κ-δ)*R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hδκ))).const_mul ((1+M)*B)
  filter_upwards [hSize,hExp.eventually (gt_mem_nhds hr),hWeighted.eventually (gt_mem_nhds hε)]
    with R hR hSmall hWeightedSmall z hz
  have hqNorm : ‖q R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hR z hz)).trans hSmall.le
  have hqBall : q R z ∈ closedBall (0 : V) r := by
    simpa only [mem_closedBall,dist_zero_right] using hqNorm
  have hJ := hBound z.2 ⟨hz.2.1.le,hz.2.2.le⟩ (q R z) hqBall
  exact (weighted_coordinateSource_le A ψ (q R) z hM.le hJ (hR z hz)).trans_lt hWeightedSmall

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectResidual
