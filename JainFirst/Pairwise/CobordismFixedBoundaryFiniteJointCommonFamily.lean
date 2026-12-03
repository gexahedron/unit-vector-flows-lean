module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCommonCentre
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import all JainFirst.Floer.StripCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# One compatible perturbation family for a finite collection of original centres

The parameter coordinates are the disjoint sum of the already verified
finite blocks. The actual compact supported fields at those coordinates
are unchanged. Their one genuine jointly smooth compatible StripData
family is chosen just once, and the original weighted equations at all
centres read that very datum.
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

local instance finiteJointCommonFamilyFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  [Fintype κ]

omit [FiniteDimensional ℝ E] in
/-- The compatible strip datum is determined by its actual Hamiltonian
and by the actual time-target tangent endomorphism. -/
private theorem fixedBoundary_finiteJoint_stripData_eq
    {A B : StripData form} (hH : B.hamiltonian = A.hamiltonian)
    (hJ : ∀ q : ℝ × M, B.complexStructure.tangentEndomorphism q =
      A.complexStructure.tangentEndomorphism q) : B = A := by
  have he : B.complexStructure = A.complexStructure := by
    apply ContMDiffAlmostComplexStructureFamily.ext
    intro q v
    let x : TangentSpace I q.2 := v
    calc
      B.complexStructure q v = B.complexStructure.tangentEndomorphism q x :=
        (B.complexStructure.tangentEndomorphism_apply q x).symm
      _ = A.complexStructure.tangentEndomorphism q x :=
        congrArg (fun T : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 ↦ T x) (hJ q)
      _ = A.complexStructure q v := A.complexStructure.tangentEndomorphism_apply q x
  cases A
  cases B
  cases hH
  cases he
  rfl

variable (centres : κ → CobordismFixedBoundaryFiniteJointNativeCentre A i j₀ j₁ L₀ L₁)
  {hform : form.IsNondegenerate} {O : Set (ℝ × M)}
  (spans : ∀ k, CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O)

/-- One finite sum of all the original blocks and one physical
deformation of the common datum. The dependent per-centre sections have
the same parameter dimension and the same StripData family. -/
structure CobordismFixedBoundaryFiniteJointCommonFamily (margin : ℝ) where
  size : ℕ
  size_eq : size = ∑ k, (spans k).size
  fields : Fin size → CobordismFixedBoundaryFiniteJointField I M
  original_field : ∀ j, ∃ (k : κ) (l : Fin (spans k).size), fields j = (spans k).fields l
  commonSupport : Set (ℝ × M)
  commonSupport_eq : commonSupport = ⋃ j, (fields j).tsupport
  commonSupport_compact : IsCompact commonSupport
  commonSupport_subset : commonSupport ⊆ O
  compatible : ∀ j (q : ℝ × M), (fields j q).toLinearMap ∈
    (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q)
  family : (Fin size → ℝ) → StripData form
  family_zero : family 0 = A
  hamiltonian : ∀ a, (family a).hamiltonian = A.hamiltonian
  smooth : JointStripComplexSmooth (fun a ↦ (family a).complexStructure)
  frozen : ∀ a q, (a = 0 ∨ q ∉ commonSupport) →
    (family a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q
  physical_derivative : ∀ q : ℝ × M, HasFDerivAt
    (fun a ↦ (show E →L[ℝ] E from (family a).complexStructure.tangentEndomorphism q))
    (cobordismFixedBoundary_finiteDirection fields q) 0
  atCentre : ∀ k, CobordismFixedBoundaryFiniteJointCommonAt (centres k) (spans k)
    fields family commonSupport margin

/-- Concatenate the already verified local fields before choosing the
genuine common deformation. Each centre's onto derivative remains onto
because its verified finite derivative is the exact restriction to its
own coordinate block. All supports are compact inside the allowed
region, so the common support is their actual finite union, without an
unjustified closure of that open region. -/
theorem exists_cobordismFixedBoundary_finiteJoint_commonFamily_of_spans
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hFred : ∀ k, (centres k).data.linearization.IsFredholm)
    (hEnd : ∀ k out t, (centres k).endGraphPoint out t ∉ O)
    {margin : ℝ} (hMargin : 0 < margin) :
    Nonempty (CobordismFixedBoundaryFiniteJointCommonFamily centres spans margin) := by
  classical
  let S := Σ k : κ, Fin (spans k).size
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let Y (j : Fin n) : CobordismFixedBoundaryFiniteJointField I M :=
    (spans (e j).1).fields (e j).2
  let block (k : κ) : Fin (spans k).size ↪ Fin n :=
    (Function.Embedding.sigmaMk k).trans e.symm.toEmbedding
  have hBlock (k : κ) (j : Fin (spans k).size) : Y (block k j) = (spans k).fields j := by
    let g (s : S) : CobordismFixedBoundaryFiniteJointField I M := (spans s.1).fields s.2
    change g (e (e.symm ⟨k,j⟩)) = g ⟨k,j⟩
    rw [e.apply_symm_apply]
  have hN : n = ∑ k, (spans k).size := by
    simp only [n,S,Fintype.card_sigma,Fintype.card_fin]
  let K : Set (ℝ × M) := ⋃ j, (Y j).tsupport
  have hK : IsCompact K := isCompact_iUnion fun j ↦ ((spans (e j).1).support (e j).2).1
  have hKO : K ⊆ O := iUnion_subset fun j ↦ ((spans (e j).1).support (e j).2).2
  have hYK (j : Fin n) : (Y j).tsupport ⊆ K := subset_iUnion (fun j ↦ (Y j).tsupport) j
  have hY (j : Fin n) (q : ℝ × M) : (Y j q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q) :=
    (spans (e j).1).compatible (e j).2 q
  obtain ⟨B,hBH,hBs,hFreeze,hVel⟩ :=
    exists_cobordismFixedBoundary_supportedFiniteCompatibleVariation hform A Y hYK hY
  have hB₀ : B 0 = A :=
    fixedBoundary_finiteJoint_stripData_eq (hBH 0) (fun q ↦ hFreeze 0 q (Or.inl rfl))
  have hEach (k : κ) : Nonempty (CobordismFixedBoundaryFiniteJointCommonAt
      (centres k) (spans k) Y B K margin) :=
    exists_cobordismFixedBoundary_finiteJoint_commonAt (centres k) (spans k)
      hZero (hFred k) Y B hBH hBs hVel hK.isClosed hFreeze
      (fun out t ht ↦ hEnd k out t (hKO ht)) hMargin (block k) (hBlock k)
  exact ⟨{ size := n
           size_eq := hN
           fields := Y
           original_field := fun j ↦ ⟨(e j).1,(e j).2,rfl⟩
           commonSupport := K
           commonSupport_eq := rfl
           commonSupport_compact := hK
           commonSupport_subset := hKO
           compatible := hY
           family := B
           family_zero := hB₀
           hamiltonian := hBH
           smooth := hBs
           frozen := hFreeze
           physical_derivative := hVel
           atCentre := fun k ↦ Classical.choice (hEach k) }⟩

omit spans in
/-- For a finite collection of genuine nonstationary zero-H strips,
each having an actual visit to the one allowed open set off all the
chord graphs, construct one genuine compatible finite family whose
actual augmented derivative is onto at every one of those centres.
No conclusion is made for other strips or for which open set the
paper's specific perturbation class admits. -/
theorem exists_cobordismFixedBoundary_finiteJoint_commonFamily_atVisits
    [I.Boundaryless] (hform : form.IsNondegenerate) (hO : IsOpen O)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hNonstationary : ∀ k, (centres k).strip.Nonstationary)
    (hFred : ∀ k, (centres k).data.linearization.IsFredholm)
    (hEnd : ∀ k out t, (centres k).endGraphPoint out t ∉ O)
    (hHit : ∀ k, ∃ z ∈ openStrip, (z.2, stripMap (centres k).strip.map z) ∈ O)
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ spans : ∀ k, CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O,
      Nonempty (CobordismFixedBoundaryFiniteJointCommonFamily centres spans margin) := by
  let S (k : κ) : CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O :=
    Classical.choice (exists_cobordismFixedBoundary_finiteJoint_localSpan_atVisit
      (centres k) hform hZero (hNonstationary k) (hFred k) hO (hEnd k) (hHit k))
  exact ⟨S, exists_cobordismFixedBoundary_finiteJoint_commonFamily_of_spans centres S
    hZero hFred hEnd hMargin⟩

end JainFirst.Pairwise
