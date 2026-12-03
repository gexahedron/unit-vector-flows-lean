module

public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# An original zero chart at an arbitrary regular point of one joint map

Both the open ambient neighborhood and the open kernel coordinates
come from the implicit-function chart of the original equation. The
coordinate parameter projection detects non-surjective state
derivatives at every zero of that neighborhood. No change of the
equation or of its common parameter space is made at a new centre.
-/

public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false

section Chart

variable {X P Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- One original chart of the literal zero subtype, with an open
coordinate restriction whose image is exactly the zero subtype over an
ambient open neighborhood. -/
structure CobordismFixedBoundaryFiniteJointRegularAtChart
    (f : X × P → Y) (D : X × P →L[ℝ] Y) (a : X × P) (ha : f a = 0)
    (U : Set (X × P)) where
  neighborhood : Set (X × P)
  neighborhood_open : IsOpen neighborhood
  neighborhood_center : a ∈ neighborhood
  neighborhood_subset : neighborhood ⊆ U
  chart : OpenPartialHomeomorph ↥{q | f q = 0} ↥D.ker
  coordinateTarget : Set D.ker
  coordinateTarget_open : IsOpen coordinateTarget
  coordinateTarget_zero : (0 : D.ker) ∈ coordinateTarget
  coordinateTarget_subset : coordinateTarget ⊆ chart.target
  inverse_region : chart.symm '' coordinateTarget = Subtype.val ⁻¹' neighborhood
  inverse_origin : chart.symm 0 = ⟨a,ha⟩
  inverse_smooth : ContDiffOn ℝ ∞
    (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X × P)) coordinateTarget
  inverse_derivative : HasStrictFDerivAt
    (fun k ↦ ((chart.symm k : ↥{q | f q = 0}) : X × P)) D.ker.subtypeL 0
  parameter_onto_iff : ∀ k ∈ coordinateTarget,
    Surjective (fderiv ℝ (fun v ↦ ((chart.symm v : ↥{q | f q = 0}) : X × P).2) k) ↔
      Surjective ((fderiv ℝ f ((chart.symm k : ↥{q | f q = 0}) : X × P)).comp
        (ContinuousLinearMap.inl ℝ X P))

namespace CobordismFixedBoundaryFiniteJointRegularAtChart

variable {f : X × P → Y} {D : X × P →L[ℝ] Y} {a : X × P} {ha : f a = 0}
  {U : Set (X × P)} (C : CobordismFixedBoundaryFiniteJointRegularAtChart f D a ha U)

/-- Read the original parameter, not a parameter recentered at this chart. -/
@[expose] def parameterProjection (k : D.ker) : P :=
  ((C.chart.symm k : ↥{q | f q = 0}) : X × P).2

/-- Values of the literal parameter projection at critical points of
this chart's open coordinate restriction. -/
@[expose] def criticalValues : Set P :=
  C.parameterProjection '' (C.coordinateTarget ∩
    {k | ¬ Surjective (fderiv ℝ C.parameterProjection k)})

/-- Every value in this local critical image is precisely the parameter
of a non-regular state solution in the chart's original ambient open
neighborhood, and conversely. -/
theorem mem_criticalValues_iff (p : P) :
    p ∈ C.criticalValues ↔
      ∃ x : X, (x,p) ∈ C.neighborhood ∧ f (x,p) = 0 ∧
        ¬ Surjective ((fderiv ℝ f (x,p)).comp (ContinuousLinearMap.inl ℝ X P)) := by
  constructor
  · rintro ⟨k,⟨hk,hbad⟩,hp⟩
    let q : X × P := ((C.chart.symm k : ↥{v | f v = 0}) : X × P)
    have hq : (q.1,p) = q := Prod.ext rfl hp.symm
    have hqU : q ∈ C.neighborhood := by
      change C.chart.symm k ∈ Subtype.val ⁻¹' C.neighborhood
      rw [← C.inverse_region]
      exact ⟨k,hk,rfl⟩
    refine ⟨q.1, ?_, ?_, ?_⟩
    · rwa [hq]
    · rw [hq]
      exact (C.chart.symm k).property
    · rw [hq]
      exact fun hs ↦ hbad ((C.parameter_onto_iff k hk).2 hs)
  · rintro ⟨x,hx,hzero,hbad⟩
    let z : ↥{q | f q = 0} := ⟨(x,p),hzero⟩
    have hz : z ∈ C.chart.symm '' C.coordinateTarget := by
      rw [C.inverse_region]
      exact hx
    obtain ⟨k,hk,heq⟩ := hz
    have he : ((C.chart.symm k : ↥{q | f q = 0}) : X × P) = (x,p) :=
      congrArg Subtype.val heq
    refine ⟨k,⟨hk,fun hs ↦ hbad ?_⟩,congrArg Prod.snd he⟩
    simpa only [he] using (C.parameter_onto_iff k hk).1 hs

/-- Only the dimension of this actual joint kernel and of the one
parameter space matters to the finite-dimensional Sard application. -/
theorem measure_criticalValues_eq_zero [FiniteDimensional ℝ D.ker]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsAddHaarMeasure μ] : μ C.criticalValues = 0 := by
  have hSmooth : ContDiffOn ℝ ∞ C.parameterProjection C.coordinateTarget :=
    C.inverse_smooth.snd
  exact addHaar_image_criticalPoints_eq_zero (U := C.coordinateTarget)
    (f := C.parameterProjection) (n := ∞) μ
    (fun _ hk ↦ hSmooth.contDiffAt (C.coordinateTarget_open.mem_nhds hk)) (by simp)

end CobordismFixedBoundaryFiniteJointRegularAtChart

end Chart

section Build

variable {X P Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The actual implicitly defined zero chart at an arbitrary solution of
the original equation. The base point need not have zero state or zero
parameter. -/
theorem cobordismFixedBoundary_finiteJoint_regularAtChart
    {f : X × P → Y} {U : Set (X × P)} {x : X} {p : P}
    {A₁ : X →L[ℝ] Y} {A₂ : P →L[ℝ] Y}
    (hU : IsOpen U) (haU : (x,p) ∈ U) (hCont : ContDiffOn ℝ ∞ f U)
    (hf : HasStrictFDerivAt f (A₁.coprod A₂) (x,p)) (ha : f (x,p) = 0)
    (hFred : (A₁.coprod A₂).IsFredholm) (hOn : Surjective (A₁.coprod A₂)) :
    Nonempty (CobordismFixedBoundaryFiniteJointRegularAtChart f (A₁.coprod A₂) (x,p) ha U) := by
  let D := A₁.coprod A₂
  let hr : D.range = ⊤ := LinearMap.range_eq_top.2 hOn
  let hk : D.ker.ClosedComplemented := hFred.closedComplemented_ker
  let Φ := levelSetChart hf hr hk ha
  let Ξ := hf.implicitToOpenPartialHomeomorphOfComplemented f D hr hk
  let Ω := hf.implicitCoordSource hr hk
  let V := U ∩ Ω
  have hV : IsOpen V := hU.inter (hf.isOpen_implicitCoordSource hr hk)
  have hVa : (x,p) ∈ V := ⟨haU,hf.mem_implicitCoordSource hr hk⟩
  let W := Ξ.source ∩ V
  have hW : IsOpen W := Ξ.open_source.inter hV
  have hWa : (x,p) ∈ W :=
    ⟨hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hr hk,hVa⟩
  let S : Set ↥{q | f q = 0} := Subtype.val ⁻¹' V
  let G := Φ.target ∩ Φ.symm ⁻¹' S
  have hG : IsOpen G := Φ.isOpen_inter_preimage_symm (hV.preimage continuous_subtype_val)
  have hG₀ : (0 : D.ker) ∈ G := by
    refine ⟨mem_levelSetChart_target hf hr hk ha, ?_⟩
    change Φ.symm 0 ∈ S
    rw [show Φ.symm 0 = ⟨(x,p),ha⟩ from levelSetChart_symm_zero hf hr hk ha]
    exact hVa
  have hImg : Φ.symm '' G = Φ.source ∩ S := by
    ext z
    constructor
    · rintro ⟨k,⟨hkt,hks⟩,rfl⟩
      exact ⟨Φ.map_target hkt,hks⟩
    · rintro ⟨hz,hzs⟩
      refine ⟨Φ z,⟨Φ.map_source hz, ?_⟩,Φ.left_inv hz⟩
      change Φ.symm (Φ z) ∈ S
      rwa [Φ.left_inv hz]
  have hRegion : Φ.symm '' G = Subtype.val ⁻¹' W := by
    rw [hImg, show Φ.source = Subtype.val ⁻¹' Ξ.source from levelSetChart_source hf hr hk ha]
    rfl
  refine ⟨{ neighborhood := W
            neighborhood_open := hW
            neighborhood_center := hWa
            neighborhood_subset := fun _ hq ↦ hq.2.1
            chart := Φ
            coordinateTarget := G
            coordinateTarget_open := hG
            coordinateTarget_zero := hG₀
            coordinateTarget_subset := inter_subset_left
            inverse_region := hRegion
            inverse_origin := levelSetChart_symm_zero hf hr hk ha
            inverse_smooth := ?_
            inverse_derivative := hasStrictFDerivAt_coe_levelSetChart_symm hf hr hk ha
            parameter_onto_iff := ?_ }⟩
  · intro k hkg
    have hq : ((Φ.symm k : ↥{q | f q = 0}) : X × P) ∈ V := hkg.2
    exact (contDiffAt_coe_levelSetChart_symm_of_mem hf hr hk ha hkg.1 hq.2
      (hCont.contDiffAt (hU.mem_nhds hq.1))).contDiffWithinAt
  · intro k hkg
    let q : X × P := ((Φ.symm k : ↥{z | f z = 0}) : X × P)
    have hq : q ∈ V := hkg.2
    let T := fderiv ℝ f q
    have hT : HasFDerivAt f
        ((T.comp (ContinuousLinearMap.inl ℝ X P)).coprod
          (T.comp (ContinuousLinearMap.inr ℝ X P))) q := by
      rw [ContinuousLinearMap.coprod_comp_inl_inr]
      exact ((hCont.contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
    have heq : levelSetParameterMap hf hOn hk ha =
        (fun v ↦ ((Φ.symm v : ↥{z | f z = 0}) : X × P).2) :=
      funext (levelSetParameterMap_apply hf hOn hk ha)
    simpa only [heq] using
      surjective_fderiv_levelSetParameterMap_iff_of_mem hf hOn hk ha hkg.1 hq.2 hT

end Build

end JainFirst.Pairwise
