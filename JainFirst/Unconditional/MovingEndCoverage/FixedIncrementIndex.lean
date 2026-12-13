module

public import JainFirst.Unconditional.MovingEndCoverage.Tail
public import JainFirst.Unconditional.MovingEndCoverage.Bounds
public import JainFirst.Unconditional.MovingEndInverse.Displaced
public import TauCeti.Analysis.Fredholm.Criteria
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! The joint derivative on the same selected moving end correction has
index one; its actual fixed-increment state derivative has index zero.
The fixed increment is not set to zero, and no full joint inverse is claimed. -/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.Unconditional.MovingEndInverse
open JainFirst.Native.StripAnalysis

set_option autoImplicit false

private theorem index_of_hyperplane_inclusion
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ι : U →L[ℝ] V) (l : V →L[ℝ] ℝ) (hi : Injective ι)
    (hs : Surjective l) (hr : ι.range = l.ker) :
    ι.IsFredholm ∧ ι.index = -1 := by
  let e := l.toLinearMap.quotKerEquivOfSurjective hs
  let _ : FiniteDimensional ℝ (V ⧸ ι.range) := by
    rw [hr]
    exact e.symm.finiteDimensional
  have hc : IsClosed (ι.range : Set V) := by
    rw [hr]
    exact l.isClosed_ker
  have hOne : Module.finrank ℝ (V ⧸ ι.range) = 1 := by
    rw [hr]
    simpa using e.finrank_eq
  have hf : ι.IsFredholm := .of_injective hi hc
  refine ⟨hf,?_⟩
  rw [ι.index_of_injective hi,hOne,Nat.cast_one]

private theorem same_slice_isInvertible
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {phase : X →L[ℝ] ℝ} {D₀ D : X × ℝ →L[ℝ] Y} {M : ℝ}
    (hInv : HasPhysicalJointInverse phase D₀ M)
    (hSmall : M * ‖D-D₀‖ ≤ 1/2) :
    (D.comp (sliceInclusion phase)).IsInvertible := by
  obtain ⟨e,he,hM⟩ := hInv
  let i := sliceInclusion phase
  have he' : e.toContinuousLinearMap = D₀.comp i := he
  let Q := i.comp e.symm.toContinuousLinearMap
  have hQ : ‖Q‖ ≤ M := by
    refine Q.opNorm_le_bound ((norm_nonneg _).trans hM) fun y ↦ ?_
    change ‖e.symm y‖ ≤ M * ‖y‖
    exact e.symm.toContinuousLinearMap.le_of_opNorm_le hM y
  have hPhase (y : Y) : phase (Q y).1 = 0 := (e.symm y).1.property
  have hR : D₀.comp Q = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    change (D₀.comp i) (e.symm y) = y
    rw [← he']
    exact e.apply_symm_apply y
  have hL (z : X × ℝ) (hz : phase z.1 = 0) : Q (D₀ z) = z := by
    let y : phase.ker × ℝ := (⟨z.1,hz⟩,z.2)
    change i (e.symm ((D₀.comp i) y)) = z
    rw [← he']
    exact congrArg i (e.symm_apply_apply y)
  have hDiff : D.comp Q - ContinuousLinearMap.id ℝ Y = (D-D₀).comp Q := by
    calc
      D.comp Q - ContinuousLinearMap.id ℝ Y = D.comp Q - D₀.comp Q := by rw [hR]
      _ = (D-D₀).comp Q := ContinuousLinearMap.ext fun _ ↦ rfl
  have hRight : ‖D.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ 1/2 := by
    rw [hDiff]
    calc
      ‖(D-D₀).comp Q‖ ≤ ‖D-D₀‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * ‖D-D₀‖ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _ ≤ 1/2 := hSmall
  have hLeft (z : X × ℝ) (hz : phase z.1 = 0) : ‖Q (D z) - z‖ ≤ 1/2 * ‖z‖ := by
    have hh : Q (D z) - z = Q ((D-D₀) z) := by
      calc
        Q (D z) - z = Q (D z) - Q (D₀ z) := congrArg (Q (D z) - ·) (hL z hz).symm
        _ = Q ((D-D₀) z) := by rw [ContinuousLinearMap.sub_apply,map_sub]
    rw [hh]
    calc
      ‖Q ((D-D₀) z)‖ ≤ M * ‖(D-D₀) z‖ := Q.le_of_opNorm_le hQ _
      _ ≤ M * (‖D-D₀‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((D-D₀).le_opNorm z) ((norm_nonneg _).trans hM)
      _ ≤ 1/2 * ‖z‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  obtain ⟨a,ha,-⟩ := inverse_on_physical_slice phase D Q hPhase hRight hLeft
  exact ⟨a,ha⟩

private theorem joint_and_state_index
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (phase : X →L[ℝ] ℝ) (D : X × ℝ →L[ℝ] Y) (hn : phase ≠ 0)
    (hInv : (D.comp (sliceInclusion phase)).IsInvertible) :
    D.IsFredholm ∧ D.index = 1 ∧
      (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).IsFredholm ∧
      (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).index = 0 := by
  let i := sliceInclusion phase
  let l := phase.comp (ContinuousLinearMap.fst ℝ X ℝ)
  let _ : CompleteSpace phase.ker := phase.isClosed_ker.completeSpace_coe
  have hEval : ∃ w, phase w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hEval
  have hSurj (t : ℝ) : ∃ z : X × ℝ, l z = t := by
    refine ⟨((t / phase w) • w,0),?_⟩
    change phase ((t / phase w) • w) = t
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]
  have hInject : Injective i := by
    intro z w h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have hRange : i.range = l.ker := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact w.1.property
    · intro hz
      exact ⟨(⟨z.1,hz⟩,z.2),rfl⟩
  obtain ⟨hi, hii⟩ := index_of_hyperplane_inclusion i l hInject hSurj hRange
  obtain ⟨e,he⟩ := hInv
  have he' : e.toContinuousLinearMap = D.comp i := he
  have hRestricted : (D.comp i).IsFredholm := by
    rw [← he']
    exact e.isFredholm
  have hD : D.IsFredholm := hi.comp_iff_left.mp hRestricted
  have hRestrictedIndex : (D.comp i).index = 0 := by
    rw [← he']
    exact e.index_eq_zero
  have hIndex := hD.index_comp hi
  change (D.comp i).index = D.index + i.index at hIndex
  rw [hRestrictedIndex,hii] at hIndex
  have hOne : D.index = 1 := by omega
  let j := ContinuousLinearMap.inl ℝ X ℝ
  let s := ContinuousLinearMap.snd ℝ X ℝ
  have hInject' : Injective j := fun _ _ h ↦ congrArg Prod.fst h
  have hSurj' : Surjective s := fun t ↦ ⟨(0,t),rfl⟩
  have hRange' : j.range = s.ker := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      rfl
    · intro hz
      change z.2 = 0 at hz
      exact ⟨z.1,Prod.ext rfl hz.symm⟩
  obtain ⟨hj,hji⟩ := index_of_hyperplane_inclusion j s hInject' hSurj' hRange'
  refine ⟨hD,hOne,hD.comp hj,?_⟩
  have h := hD.index_comp hj
  change (D.comp j).index = D.index + j.index at h
  rw [hOne,hji] at h
  exact h.trans (by norm_num)

end JainFirst.Unconditional.MovingEndCoverage

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance sameQStateIndexLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance sameQStateIndexFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance sameQStateIndexProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance sameQStateIndexJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



local notation "Lo" => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
local notation "Hi" => (fun _ : ChordInterval ↦ range j₁)
set_option quotPrecheck false in
local notation "LBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordStart)))
set_option quotPrecheck false in
local notation "HBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordFinish)))

open NativeSelectedContinuationReadoutDraft Native.StripAnalysis Native.Slice.Block
open NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets

local notation "Retained" => EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c

open JainFirst.Unconditional.MovingEndCoverage
set_option quotPrecheck false


variable {f g : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {U : ℝ → C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {r : ℝ → ℝ} (X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c f g U r)

local notation "corr" => (EndEquation.Corrected W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c)
local notation "estimateAt" => (EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X)

variable {X}
  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {side : Bool} {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side M)

open JainFirst.Unconditional.ContinuationCoherentCorrections
open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.MovingEndCoverage
open JainFirst.StripGluing

/-- On the same held tail, the actual joint derivative has index one and the
fixed actual increment state derivative has index zero. Nonvanishing is for
the literal physical phase stored on that tail, not for any alternative test. -/
theorem EndTail.eventually_joint_and_fixedState_index
    (hform : form.IsNondegenerate) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hPhaseNZ : ∀ᶠ R in atTop, ∀ (h : Q.start ≤ R),
      let E := X.equation R (Q.start_le.trans h)
      ∀ phase : StripW1p δ E.planes 4 →L[ℝ] ℝ,
        (∀ y, phase y = ∫ z, J₀.cutoff (z+(breakingShift side R,0)) *
          (Real.exp (-δ * |z.1|) *
            J₀.covector (V (z+(breakingShift side R,0)) ((E.tube.frame 0 z).symm (y.val z).1))) ∂ν) →
        phase ≠ 0) :
    ∀ᶠ R in atTop, ∀ (h : Q.start ≤ R),
      let E := X.equation R (Q.start_le.trans h)
      let x := Q.state R h
      let Djoint := fderiv ℝ E.sectionMap x
      let Dstate := fderiv ℝ (fun y ↦ E.sectionMap (y,x.2)) x.1
      Djoint.IsFredholm ∧ Djoint.index = 1 ∧ Dstate.IsFredholm ∧ Dstate.index = 0 := by
  obtain ⟨r,hr,_,_,C,hC,k,hk,H⟩ :=
    joint_control W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X.bounds hform hδ
  obtain ⟨ρ,hρ,hrho,hHalf⟩ := exists_newton_radius
    (div_pos hr hC) hM.le (show 0 ≤ k*C^2 by positivity)
  have hρr : C * ρ < r := (lt_div_iff₀' hC).mp hrho
  filter_upwards [Q.small ρ hρ,hPhaseNZ] with R hSmall hλ h
  let E := X.equation R (Q.start_le.trans h)
  let x := Q.state R h
  let f := E.sectionMap
  have hx : x ∈ ball 0 ρ := mem_ball_zero_iff.mpr (hSmall h)
  obtain ⟨hxReg,_,phase,hPhase,hInv,_⟩ := Q.corrected R h
  have hReg : x ∈ E.tube.region ×ˢ (univ : Set ℝ) := ⟨hxReg,mem_univ _⟩
  have hDer : DifferentiableAt ℝ f x :=
    ((E.smooth _ hReg).contDiffAt ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds hReg)
      ).differentiableAt (by simp)
  have hRemainder :
      HasFDerivAt (remainder f (fderiv ℝ f 0)) (fderiv ℝ f x - fderiv ℝ f 0) x :=
    (hDer.hasFDerivAt.sub_const (f 0)).sub (fderiv ℝ f 0).hasFDerivAt
  have hDiff : ‖fderiv ℝ f x-fderiv ℝ f 0‖ ≤ 2*(k*C^2)*ρ := by
    have hkC : 0 ≤ k*C^2 := by positivity
    apply hRemainder.le_of_lip' (by positivity : 0 ≤ 2*(k*C^2)*ρ)
    filter_upwards [(isOpen_ball.mem_nhds hx)] with y hy
    have hx' := mem_ball_zero_iff.mp hx
    have hy' := mem_ball_zero_iff.mp hy
    refine ((H E).quadratic hr hC.le hk hρr y (ball_subset_closedBall hy)
      x (ball_subset_closedBall hx)).trans ?_
    calc
      k*C^2*(‖y‖+‖x‖)*‖y-x‖ ≤ k*C^2*(ρ+ρ)*‖y-x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hy'.le hx'.le) hkC)
          (norm_nonneg _)
      _ = 2*(k*C^2)*ρ*‖y-x‖ := by ring
  have hMdiff : M * ‖fderiv ℝ f x-fderiv ℝ f 0‖ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hDiff hM.le).trans ?_
    nlinarith only [hHalf]
  have hFixed :
      HasFDerivAt (fun y ↦ f (y,x.2))
        ((fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ (StripW1p δ E.planes 4) ℝ)) x.1 :=
    hDer.hasFDerivAt.comp x.1 (hasFDerivAt_prodMk_left x.1 x.2)
  let _ : CompleteSpace (StripW1p δ E.planes 4) := Submodule.topologicalClosure.completeSpace _
  have hFull := joint_and_state_index phase (fderiv ℝ f x) (hλ h phase hPhase)
    (same_slice_isInvertible hInv hMdiff)
  change (fderiv ℝ f x).IsFredholm ∧ (fderiv ℝ f x).index = 1 ∧
    (fderiv ℝ (fun y ↦ f (y,x.2)) x.1).IsFredholm ∧
    (fderiv ℝ (fun y ↦ f (y,x.2)) x.1).index = 0
  rw [hFixed.fderiv]
  exact hFull

/--
info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_joint_and_fixedState_index

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
