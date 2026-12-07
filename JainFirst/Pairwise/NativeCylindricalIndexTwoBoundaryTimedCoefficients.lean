module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCoefficientRegion
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-!
# Displaced coefficients for the true time-dependent cylindrical source

Time is an explicit parameter of the target structure, not frozen or
omitted. For the actual common-chart interpolation, the moving source
frame reads both the transverse principal and the base residual exactly.
Finite compact feature-jet regions then give a uniform fibre estimate.
This does not claim that a completed full-strip derivative or its three
patch maps have already been constructed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients

open JainFirst.Analysis JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local instance (priority := 100) indexTwoBoundaryTimedCompleteSpace (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    CompleteSpace V :=
  FiniteDimensional.completeSpace ℝ V

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (Z × (Point →L[ℝ] Z))
local notation "TimedJet" => (ℝ × Jet)
local notation "Endo" => (E →L[ℝ] E)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

/-- The actual moving-frame principal coefficient retains the transverse
time at which the original structure is evaluated. -/
def principal (Φ : Z × E → E) (J : ℝ × E → Endo) (p : TimedJet × E) : Endo := by
  let Jt : E → E →L[ℝ] E := fun x ↦ J (p.1.1,x)
  exact JainFirst.Floer.V4.compactSplicePrincipal Φ Jt (p.1.2,p.2)

/-- The actual moving-frame source offset includes both derivatives of
the displaced geometric base. No ∂tJ term is inserted into the CR source. -/
def zeroth (Φ : Z × E → E) (J : ℝ × E → Endo) (p : TimedJet × E) : E := by
  let Jt : E → E →L[ℝ] E := fun x ↦ J (p.1.1,x)
  exact JainFirst.Floer.V4.compactSpliceLowerOrder Φ Jt (p.1.2,p.2)

/-- The time-dependent coefficient is smooth in the SAME geometry,
including the time/feature variables, not just for each separate t. -/
theorem contDiffAt_timedCoefficients (Φ : Z × E → E) (J : ℝ × E → Endo)
    {p : TimedJet × E}
    (hΦ : ContDiffAt ℝ ∞ Φ (p.1.2.1,p.2))
    (hJ : ContDiffAt ℝ ∞ J (p.1.1,Φ (p.1.2.1,p.2)))
    (hInv : (fiberDerivative Φ (p.1.2.1,p.2)).IsInvertible) :
    ContDiffAt ℝ ∞ (principal Φ J) p ∧ ContDiffAt ℝ ∞ (zeroth Φ J) p := by
  let read (q : TimedJet × E) : Z × E := (q.1.2.1,q.2)
  have hRead : ContDiff ℝ ∞ read :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  have hFrame : ContDiffAt ℝ ∞ (fun q : TimedJet × E ↦ fiberDerivative Φ (read q)) p :=
    (((hΦ.fderiv_right (m := ∞) (by simp)).comp p hRead.contDiffAt).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z E)))
  have hInverse := hFrame.clm_inverse hInv
  have hJ' : ContDiffAt ℝ ∞ (fun q : TimedJet × E ↦ J (q.1.1,Φ (read q))) p :=
    hJ.comp p ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
      (hΦ.comp p hRead.contDiffAt))
  have hPart₀ : ContDiffAt ℝ ∞ (fun q : TimedJet × E ↦
      (fderiv ℝ Φ (read q)).comp (ContinuousLinearMap.inl ℝ Z E)) p :=
    (((hΦ.fderiv_right (m := ∞) (by simp)).comp p hRead.contDiffAt).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inl ℝ Z E)))
  have hPart : ContDiffAt ℝ ∞ (fun q : TimedJet × E ↦
      chartBaseFDeriv Φ (read q).1 (read q).2) p := by
    refine hPart₀.congr_of_eventuallyEq ?_
    have h := ((hΦ.of_le (by simp)) : ContDiffAt ℝ 1 Φ (read p)).eventually (by simp)
    filter_upwards [hRead.continuous.continuousAt.tendsto.eventually h] with q hq
    exact chartBaseFDeriv_eq_comp_inl (hq.differentiableAt one_ne_zero)
  have hJet (v : Point) : ContDiff ℝ ∞ (fun q : TimedJet × E ↦ q.1.2.2 v) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_const
  refine ⟨hInverse.clm_comp (hJ'.clm_comp hFrame),?_⟩
  exact hInverse.clm_apply ((hPart.clm_apply (hJet ds).contDiffAt).add
    (hJ'.clm_apply (hPart.clm_apply (hJet dt).contDiffAt)))

omit [FiniteDimensional ℝ E] in
/-- Exact differential identity at the genuine spatial splice. Internally
one uses the smooth finite-feature construction, and at the evaluation
point reads the ORIGINAL time-dependent structure at w.2. -/
theorem timedCoefficients_eq_actual (Φ : Z × E → E) (J : ℝ × E → Endo)
    (q : Point → Z) {w : Point} {x : E}
    (_hΦ : DifferentiableAt ℝ Φ (q w,x)) (_hq : DifferentiableAt ℝ q w) :
    let P : Point × E → E := fun y ↦ Φ (q y.1,y.2)
    let D : E →L[ℝ] E := chartFibreFDeriv P w x
    principal Φ J ((w.2,q w,fderiv ℝ q w),x) = D.inverse.comp ((J (w.2,P (w,x))).comp D) ∧
    zeroth Φ J ((w.2,q w,fderiv ℝ q w),x) = D.inverse
      (spatialChartCRResidual P (fun y ↦ J (w.2,y)) ds dt w x) := by
  exact compactSpliceCoefficients_eq_actual Φ (fun y ↦ J (w.2,y)) q _hΦ _hq

omit [FiniteDimensional ℝ E] in
/-- For the fixed selected middle chord, a stationary finite jet has
exactly the same time-dependent principal `J(t,0)` and zero geometric
lower-order coefficient. The retained smooth weight correction will be
applied to this zero-order slot separately, not dropped. -/
theorem stationaryTimedJet_coefficients (Φ : Z × E → E) (J : ℝ × E → Endo) (t : ℝ) (z : Z)
    (hZero : Φ (z,0) = 0)
    (hFrame : fiberDerivative Φ (z,0) = ContinuousLinearMap.id ℝ E) :
    let q : TimedJet := (t,z,0)
    principal Φ J (q,0) = J (t,0) ∧
      fderiv ℝ (fun v : E ↦ zeroth Φ J (q,v)) (0 : E) = (0 : E →L[ℝ] E) := by
  dsimp only
  constructor
  · simp only [principal,compactSplicePrincipal,hZero,hFrame,
      ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp]
  · have h : (fun v : E ↦ zeroth Φ J ((t,z,0),v)) = (fun _ : E ↦ (0 : E)) := by
      funext v
      simp [zeroth,compactSpliceLowerOrder,spatialChartCRResidual]
    rw [h, fderiv_const_apply]

/-- The actual displaced original structure and source offset have one
joint Lipschitz bound in the displacement variable on a true compact
parameter set. This is the finite coefficient estimate used before
applying the original weighted Sobolev/Newton machinery. -/
theorem exists_timed_splice_fibre_lipschitz (Φ : Z × E → E) (J : ℝ × E → Endo)
    {K U : Set TimedJet} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : ℝ} (hr : 0 < r)
    (hExact : ∀ p ∈ U ×ˢ ball (0 : E) r,
      ContDiffAt ℝ ∞ Φ (p.1.2.1,p.2) ∧
      ContDiffAt ℝ ∞ J (p.1.1,Φ (p.1.2.1,p.2)) ∧
      (fiberDerivative Φ (p.1.2.1,p.2)).IsInvertible) :
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ∀ x y : E, x ∈ ball 0 (r/2) → y ∈ ball 0 (r/2) →
      ‖principal Φ J (q,x)-principal Φ J (q,y)‖ ≤ C*‖x-y‖ ∧
      ‖fiberHadamardFactor (zeroth Φ J) (q,x)-
        fiberHadamardFactor (zeroth Φ J) (q,y)‖ ≤ C*‖x-y‖ := by
  have hLocal (p : TimedJet × E) (hp : p ∈ U ×ˢ ball (0 : E) r) :=
    contDiffAt_timedCoefficients Φ J (hExact p hp).1 (hExact p hp).2.1 (hExact p hp).2.2
  exact exists_spatialSplice_fibre_lipschitz_of_compact (principal Φ J) (zeroth Φ J) hK hU hKU hr
    (fun p hp ↦ (hLocal p hp).1.contDiffWithinAt) (fun p hp ↦ (hLocal p hp).2.contDiffWithinAt)

section ActualChart

open JainFirst.Floer JainFirst.NativeInterface.V2

variable {X Y E' H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- On any compact set of actual selected finite feature jets, membership
in the constructed same-chart ball implies the quantitative coefficient
bound with the original A. No separately supplied coefficient regularity,
frame invertibility or chart/source premise is needed. The compact jet
capture for the actual long-neck family is a separate application. -/
theorem exists_original_chart_timed_splice_fibre_lipschitz
    (A : StripData form) (ψ : PartialDiffeomorph I 𝓘(ℝ,E') M E' ∞)
    {a : C(ChordInterval × ChordInterval,X)} {b : C(ChordInterval × ChordInterval,Y)}
    {F₀ : X × E' → E'} {F₁ : Y × E' → E'} {U₀ : Set (X × E')} {U₁ : Set (Y × E')}
    {eL eR : E' ≃L[ℝ] E'} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hChart : ball (0 : E') rChart ⊆ ψ.target)
    {K : Set (ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ))))}
    (hK : IsCompact K) (hFeatures : ∀ q ∈ K, q.2.1 ∈ N.features) :
    let Φ := compactChordSplice F₀ F₁ eL eR
    let J := cobordismFixedBoundary_endComplex A ψ
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ∀ x y : E',
      x ∈ ball 0 (N.radius/2) → y ∈ ball 0 (N.radius/2) →
      ‖principal Φ J (q,x)-principal Φ J (q,y)‖ ≤ C*‖x-y‖ ∧
      ‖fiberHadamardFactor (zeroth Φ J) (q,x)-
        fiberHadamardFactor (zeroth Φ J) (q,y)‖ ≤ C*‖x-y‖ := by
  intro Φ J
  let U := (fun q : ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ))) ↦ q.2.1) ⁻¹' N.features
  have hU : IsOpen U := N.features_isOpen.preimage (continuous_fst.comp continuous_snd)
  apply exists_timed_splice_fibre_lipschitz Φ J hK hU hFeatures N.radius_pos
  intro p hp
  have hBase : (p.1.2.1,p.2) ∈ N.features ×ˢ ball (0 : E') N.radius := hp
  have hD := N.displaced _ hp.1 _ hp.2
  have hTime : (p.1.1,Φ (p.1.2.1,p.2)) ∈ (univ : Set ℝ) ×ˢ ψ.target :=
    ⟨mem_univ _,hChart hD.2.2.2.2.1⟩
  exact ⟨(N.smooth _ hBase).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hBase),
    ((contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ) _ hTime).contDiffAt
      ((isOpen_univ.prod ψ.open_target).mem_nhds hTime),hD.2.2.2.2.2⟩

end ActualChart

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.TimedCoefficients
