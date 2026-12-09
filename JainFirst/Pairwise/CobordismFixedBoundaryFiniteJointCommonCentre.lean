module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointGivenFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointParameterBlock
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSection
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAtVisit
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Fredholm.Stabilization
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Original centres for one common supported weighted family

Each centre retains its original strip, actual boundary tube, weight,
trace planes and native state section. The finite cokernel-killing
block of that centre sits inside a given common field sum. In the
literal weighted target its derivative is exactly that block's old
derivative, and the actual nearby-state section for the common family
has its original state operator and an onto augmented derivative.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance finiteJointCommonCentreFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {form : SmoothTwoForm I M}

local notation "Raw" => StripLp (E := E) 4

/-- An original fixed-boundary weighted centre, all of whose geometric
and analytic data are tied to the same indicated reference datum. -/
structure CobordismFixedBoundaryFiniteJointNativeCentre
    (A : StripData form) (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (L₀ L₁ : Set M) where
  input : HamiltonianChord A L₀ L₁
  output : HamiltonianChord A L₀ L₁
  strip : Strip A input output
  frame : CobordismFixedBoundaryAmbientFrame i strip.map
  tube : CobordismFixedBoundaryCompactTube i j₀ j₁ strip.map frame.matrix
  weight : ℝ
  planes : Bool → ℝ → Submodule ℝ E
  data : CobordismFixedBoundarySpatialSectionData A tube weight planes

variable {A : StripData form}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {L₀ L₁ : Set M}
  (c : CobordismFixedBoundaryFiniteJointNativeCentre A i j₀ j₁ L₀ L₁)

namespace CobordismFixedBoundaryFiniteJointNativeCentre

/-- The two whole literal time-target chord graphs of the centre. -/
@[expose] def endGraphPoint (out : Bool) (t : ChordInterval) : ℝ × M :=
  (t.val, (if out then c.output else c.input).val t)

/-- The weighted direction read in exactly this centre's physical
strip frame and its exact original growing longitudinal weight. -/
@[expose] def measuredDirection {n : ℕ}
    (Y : Fin n → CobordismFixedBoundaryFiniteJointField I M)
    (a : Fin n → ℝ) (z : Point) : E :=
  Real.exp (c.weight * |z.1|) •
    (c.frame.frame (stripParameter z.1, chordParameter z.2)).symm
      (cobordismFixedBoundary_finiteDirection Y (z.2, stripMap c.strip.map z) a
        (show E from mfderiv 𝓘(ℝ, Point) I (stripMap c.strip.map) z dt))

end CobordismFixedBoundaryFiniteJointNativeCentre

/-- The verified individual finite cokernel-killing span, remembering
its exact native weighted derivative and each field's compact support
already closed inside the allowed open region. -/
structure CobordismFixedBoundaryFiniteJointLocalSpan
    (hform : form.IsNondegenerate) (O : Set (ℝ × M)) where
  size : ℕ
  fields : Fin size → CobordismFixedBoundaryFiniteJointField I M
  support : ∀ j, IsCompact (fields j).tsupport ∧ (fields j).tsupport ⊆ O
  compatible : ∀ j (q : ℝ × M), (fields j q).toLinearMap ∈
    (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q)
  derivative : (Fin size → ℝ) →L[ℝ] Raw
  measured : ∀ a, derivative a =ᵐ[μ] c.measuredDirection fields a
  onto : Surjective (c.data.linearization.coprod derivative)

/-- The original one-centre result yields an actual local block with its
full, already closed support contained in the supplied open region. -/
theorem exists_cobordismFixedBoundary_finiteJoint_localSpan_atVisit
    [I.Boundaryless] (hform : form.IsNondegenerate)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hu : c.strip.Nonstationary) (hFred : c.data.linearization.IsFredholm)
    {O : Set (ℝ × M)} (hO : IsOpen O)
    (hEnd : ∀ out t, c.endGraphPoint out t ∉ O)
    (hHit : ∃ z ∈ openStrip, (z.2, stripMap c.strip.map z) ∈ O) :
    Nonempty (CobordismFixedBoundaryFiniteJointLocalSpan c hform O) := by
  obtain ⟨n,Y,hY,B,P,L,_,_,_,_,_,_,_,hLae,hOn⟩ :=
    exists_cobordismFixedBoundary_finiteCokernelAttachment_atVisit c.strip c.data hform
      hZero hu hFred hO hEnd hHit
  exact ⟨{ size := n
           fields := Y
           support := fun j ↦ ⟨(hY j).1,(hY j).2.1⟩
           compatible := fun j ↦ (hY j).2.2
           derivative := L
           measured := hLae
           onto := hOn }⟩

/-- One actual section for the single common family, retaining the
literal local block and the original centre. The onto operator is the
actual joint section derivative by its original joint_derivative field. -/
structure CobordismFixedBoundaryFiniteJointCommonAt
    {hform : form.IsNondegenerate} {O : Set (ℝ × M)}
    (S : CobordismFixedBoundaryFiniteJointLocalSpan c hform O) {n : ℕ}
    (Y : Fin n → CobordismFixedBoundaryFiniteJointField I M) (B : (Fin n → ℝ) → StripData form)
    (K : Set (ℝ × M)) (margin : ℝ) where
  parameterSection : (Fin n → ℝ) → Raw
  parameterDerivative : (Fin n → ℝ) →L[ℝ] Raw
  joint : CobordismFixedBoundaryFiniteJointSection c.strip c.data B
    parameterSection parameterDerivative K margin
  measured : ∀ a, parameterDerivative a =ᵐ[μ] c.measuredDirection Y a
  block : Fin S.size ↪ Fin n
  block_fields : ∀ j, Y (block j) = S.fields j
  block_weightedDerivative :
    parameterDerivative.comp (cobordismFixedBoundary_finiteJoint_parameterBlock block) = S.derivative
  augmented_fredholm : (c.data.linearization.coprod parameterDerivative).IsFredholm
  augmented_onto : Surjective (c.data.linearization.coprod parameterDerivative)
  augmented_index : (c.data.linearization.coprod parameterDerivative).index =
    c.data.linearization.index + (n : ℤ)

/-- Realize a block of the single common actual family in the literal
weighted equation at the centre, transporting the previously verified
onto span without changing the state derivative. -/
theorem exists_cobordismFixedBoundary_finiteJoint_commonAt
    {hform : form.IsNondegenerate} {O : Set (ℝ × M)}
    (S : CobordismFixedBoundaryFiniteJointLocalSpan c hform O)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hFred : c.data.linearization.IsFredholm)
    {n : ℕ} (Y : Fin n → CobordismFixedBoundaryFiniteJointField I M)
    (B : (Fin n → ℝ) → StripData form)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hVel : ∀ q : ℝ × M, HasFDerivAt
      (fun a ↦ (show E →L[ℝ] E from (B a).complexStructure.tangentEndomorphism q))
      (cobordismFixedBoundary_finiteDirection Y q) 0)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hFreeze : ∀ a q, (a = 0 ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ out t, c.endGraphPoint out t ∉ K) {margin : ℝ} (hMargin : 0 < margin)
    (block : Fin S.size ↪ Fin n) (hBlock : ∀ j, Y (block j) = S.fields j) :
    Nonempty (CobordismFixedBoundaryFiniteJointCommonAt c S Y B K margin) := by
  obtain ⟨P,L,_,_,hPD,hPae,hLae⟩ :=
    exists_cobordismFixedBoundary_finiteJoint_weightedDerivative_of_family
      c.strip c.data hZero Y B hBH hBs hVel hK hFreeze hEnd
  obtain ⟨J⟩ := exists_cobordismFixedBoundary_supportedFinite_jointSection_of_center
    c.strip c.data hZero B hBH hBs hK hFreeze hEnd P L hPD hPae hMargin
  have hLae' : ∀ a, L a =ᵐ[μ] c.measuredDirection Y a := hLae
  have hFields : Y ∘ block = S.fields := funext hBlock
  have hEq : L.comp (cobordismFixedBoundary_finiteJoint_parameterBlock block) = S.derivative := by
    apply ContinuousLinearMap.ext
    intro a
    change L (cobordismFixedBoundary_finiteJoint_parameterBlock block a) = S.derivative a
    apply Lp.ext
    filter_upwards [hLae' (cobordismFixedBoundary_finiteJoint_parameterBlock block a),
      S.measured a] with z hnew hold
    rw [hnew,hold]
    simp only [CobordismFixedBoundaryFiniteJointNativeCentre.measuredDirection,
      cobordismFixedBoundary_finiteJoint_finiteDirection_parameterBlock,hFields]
  have hOn : Surjective (c.data.linearization.coprod L) := by
    intro y
    obtain ⟨⟨b,a⟩,ha⟩ := S.onto y
    refine ⟨(b,cobordismFixedBoundary_finiteJoint_parameterBlock block a),?_⟩
    have h := DFunLike.congr_fun hEq a
    simpa only [ContinuousLinearMap.coprod_apply, ← h, ContinuousLinearMap.comp_apply] using ha
  let _ : FiniteDimensional ℝ c.data.linearization.ker := hFred.finite_ker
  let _ : FiniteDimensional ℝ (Raw ⧸ c.data.linearization.range) := hFred.finite_coker
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hIndex : (c.data.linearization.coprod L).index = c.data.linearization.index + (n : ℤ) := by
    simpa only [hn] using ContinuousLinearMap.index_coprod c.data.linearization L
  exact ⟨{ parameterSection := P
           parameterDerivative := L
           joint := J
           measured := hLae'
           block := block
           block_fields := hBlock
           block_weightedDerivative := hEq
           augmented_fredholm := hFred.coprod_of_finiteDimensional L
           augmented_onto := hOn
           augmented_index := hIndex }⟩

namespace CobordismFixedBoundaryFiniteJointCommonAt

variable {c} {hform : form.IsNondegenerate} {O : Set (ℝ × M)}
  {S : CobordismFixedBoundaryFiniteJointLocalSpan c hform O} {n : ℕ}
  {Y : Fin n → CobordismFixedBoundaryFiniteJointField I M} {B : (Fin n → ℝ) → StripData form}
  {K : Set (ℝ × M)} {margin : ℝ}
  (D : CobordismFixedBoundaryFiniteJointCommonAt c S Y B K margin)

/-- The actual Fréchet derivative, not only a formal coproduct used in
the construction, is onto Fredholm with the original state index plus
the size of the common parameter space. -/
theorem actual_centreDerivative_properties :
    let T := fderiv ℝ D.joint.sectionMap
      ((0 : StripW1p c.weight c.planes 4), (0 : Fin n → ℝ))
    T = c.data.linearization.coprod D.parameterDerivative ∧
      T.IsFredholm ∧ Surjective T ∧ T.index = c.data.linearization.index + (n : ℤ) := by
  dsimp only
  rw [D.joint.joint_derivative.fderiv]
  exact ⟨rfl,D.augmented_fredholm,D.augmented_onto,D.augmented_index⟩

end CobordismFixedBoundaryFiniteJointCommonAt

end JainFirst.Pairwise
