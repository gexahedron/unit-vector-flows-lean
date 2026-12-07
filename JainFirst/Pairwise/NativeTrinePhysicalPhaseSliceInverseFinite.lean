module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalAssembly
public import JainFirst.Unconditional.TrineCoherentCorrections.Interfaces

/-! Common sliced inverse on the complete original finite trine carrier.
The original centre, packets and two-phase source are used directly from
the established physical/coherent interfaces. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual centre derivative has a uniformly bounded sliced inverse,
unique among right inverses with range in the exact unscaled phase slice. -/
def RetainedPhysicalSlicedAt {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X →L[ℝ] Z) (Λ : X →L[ℝ] (ℝ × ℝ)) (slice : Submodule ℝ X) (M : ℝ) : Prop :=
  ∃ Q : Z →L[ℝ] X, D.comp Q = ContinuousLinearMap.id ℝ Z ∧
    Q.range = slice ∧ ‖Q‖ ≤ M ∧ (D.prod Λ).IsInvertible ∧
    FiniteDimensional ℝ D.ker ∧ Module.finrank ℝ D.ker = 2 ∧
    (∀ Q' : Z →L[ℝ] X, D.comp Q' = ContinuousLinearMap.id ℝ Z → Set.range Q' ⊆ slice → Q' = Q)

private theorem retainedPhysicalSlicedAt_of_bounds {X Z : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X →L[ℝ] Z) (Λ : X →L[ℝ] (ℝ × ℝ)) (slice : Submodule ℝ X) (M : ℝ)
    (Q : Z →L[ℝ] X) (hQ : D.comp Q = ContinuousLinearMap.id ℝ Z) (hRange : Q.range = slice)
    (hInj : InjOn D (slice : Set X)) (hBound : ‖Q‖ ≤ M) (hAug : (D.prod Λ).IsInvertible)
    (hFin : FiniteDimensional ℝ D.ker) (hDim : Module.finrank ℝ D.ker = 2) :
    RetainedPhysicalSlicedAt D Λ slice M := by
  refine ⟨Q,hQ,hRange,hBound,hAug,hFin,hDim,?_⟩
  intro Q' hQ' hInto'
  apply ContinuousLinearMap.ext
  intro y
  have hy₀ : Q' y ∈ slice := hInto' ⟨y,rfl⟩
  have hy₁Range : Q y ∈ Q.range := ⟨y,rfl⟩
  have hy₁ : Q y ∈ slice := hRange ▸ hy₁Range
  have hImage : D (Q' y) = D (Q y) :=
    (DFunLike.congr_fun hQ' y).trans (DFunLike.congr_fun hQ y).symm
  exact hInj hy₀ hy₁ hImage

variable {D : StripData trineProductForm} {δ rate : ℝ}
  (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
  (hδ : 0 ≤ δ)
  (Φ : ∀ b : TrineHeightBrokenConfigurations D,
    TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)

local notation "ι" => TrineHeightBrokenConfigurations D

/-- The literal unscaled pair of physical functionals in the original
weighted source, in the same order as the coherent equations. -/
def originalBranchPhysicalPhases (b : ι) (ℓ : ℝ) :
    Source (A.branches b).inverse ℓ →L[ℝ] (ℝ × ℝ) :=
  let Φ₀ : Source (A.branches b).inverse ℓ →L[ℝ] ℝ :=
    (Φ b).left.test.sourceFunctional hδ ℓ (A.branches b).inverse.left_alignment
  let Φ₁ : Source (A.branches b).inverse ℓ →L[ℝ] ℝ :=
    (Φ b).right.test.sourceFunctional hδ (-ℓ) (A.branches b).inverse.right_alignment
  Φ₀.prod Φ₁

/-- The exact statement at a given member and beyond a fixed neck. -/
def OriginalBranchPhysicalSliceReady (b : ι) (M N : ℝ) : Prop :=
  ∀ (ℓ : ℝ), N ≤ ℓ → ∀ C : Packet (A.branches b).inverse ℓ,
    RetainedPhysicalSlicedAt (centreDerivative (A.branches b).inverse C)
      (originalBranchPhysicalPhases A hδ Φ b ℓ)
      (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) M

/-- The proved endpoint, parameterized by the very same selections of
source family and physical phases. -/
def HasUniformOriginalTrinePhysicalSliceInverse : Prop :=
  ∃ M > (0 : ℝ), ∃ N : ℝ, A.parameter_neck ≤ N ∧ (∀ b, (Φ b).neck ≤ N) ∧
    ∀ b, OriginalBranchPhysicalSliceReady A hδ Φ b M N

private theorem OriginalBranchPhysicalSliceReady.large
    (b : ι) {M N M' N' : ℝ} (h : OriginalBranchPhysicalSliceReady A hδ Φ b M N)
    (hM : M ≤ M') (hN : N ≤ N') : OriginalBranchPhysicalSliceReady A hδ Φ b M' N' := by
  intro ℓ hℓ C
  obtain ⟨Q,hQ,hRange,hBound,hAug,hFin,hDim,hUnique⟩ := h ℓ (hN.trans hℓ) C
  exact ⟨Q,hQ,hRange,hBound.trans hM,hAug,hFin,hDim,hUnique⟩

private abbrev originalBranchJet (b : ι) (ℓ : ℝ) (C : Packet (A.branches b).inverse ℓ) :
    Source (A.branches b).inverse ℓ →L[ℝ] Y :=
  let B := A.branches b
  let Pℓ := chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate B.splice.chart
    B.left.component.tube B.right.component.tube B.inverse.left_alignment B.inverse.right_alignment
    B.splice.planes ℓ
  stripJetOperator δ Pℓ 4 C.coefficient

set_option backward.isDefEq.respectTransparency false in
private theorem originalBranchCentre_asJet (b : ι) (ℓ : ℝ)
    (C : Packet (A.branches b).inverse ℓ) :
    centreDerivative (A.branches b).inverse C = originalBranchJet A b ℓ C := by
  let B := A.branches b
  let Bkg := trineSpatialGluingWholeBackground B.left.representative B.right.representative
    B.left.transport B.right.transport B.left.component.background B.right.component.background ℓ
  let Pr := trineSpatialGluingWholePrincipal B.left.representative.map B.right.representative.map
    D B.splice.chart B.inverse.left_alignment B.inverse.right_alignment
  let Res := trineSpatialGluingWholeResidual B.left.representative.map B.right.representative.map
    D B.splice.chart B.inverse.left_alignment B.inverse.right_alignment
  exact C.tube.spatialLinearization_eq_centreJetOperator Bkg B.inverse.whole_data.domain
    B.inverse.whole_data.domain_isOpen Pr Res C.principal_smooth C.residual_smooth

private theorem originalBranchCentre_readout (b : ι) (ℓ M : ℝ)
    (C : Packet (A.branches b).inverse ℓ)
    (h : RetainedPhysicalSlicedAt (originalBranchJet A b ℓ C)
      (originalBranchPhysicalPhases A hδ Φ b ℓ) (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) M) :
    RetainedPhysicalSlicedAt (centreDerivative (A.branches b).inverse C)
      (originalBranchPhysicalPhases A hδ Φ b ℓ) (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) M :=
  (congrArg (fun D' : Source (A.branches b).inverse ℓ →L[ℝ] Y ↦
    RetainedPhysicalSlicedAt D' (originalBranchPhysicalPhases A hδ Φ b ℓ)
      (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) M)
    (originalBranchCentre_asJet A b ℓ C)).mpr h

private theorem exists_originalBranchPhysicalSliceReady
    (b : ι) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (κ : ℝ) (hCap : OriginalTrineMiddleCap ε κ) (hδκ : δ < κ) :
    ∃ M > (0 : ℝ), ∃ N : ℝ, (Φ b).neck ≤ N ∧ OriginalBranchPhysicalSliceReady A hδ Φ b M N := by
  let B := A.branches b
  have hδabs : |δ| < κ := by simpa only [abs_of_nonneg hδ] using hδκ
  have hMid : RetainedTrineMiddleInvertible B.left B.right B.splice :=
    hCap D hH b.1 b.2.2.1 b.2.1 b.2.2.2.1 b.2.2.2.2 δ hδabs B.left B.right B.splice
  obtain ⟨M,hM,N,hN,hI⟩ := exists_trinePhysicalSliceInverse_on_retainedBranch
    B.left B.right B.splice B.inverse (A.source_data b) hδ (Φ b)
    ε hε hπ hH hRound B.left_radius_eq B.right_radius_eq hMid
  refine ⟨M,hM,N,hN,?_⟩
  intro ℓ hℓ C
  obtain ⟨Q,hQ,hRange,hInj,hAug,hFin,hDim,hBound⟩ := hI ℓ hℓ C
  apply originalBranchCentre_readout A hδ Φ b ℓ M C
  exact retainedPhysicalSlicedAt_of_bounds (originalBranchJet A b ℓ C)
    (originalBranchPhysicalPhases A hδ Φ b ℓ) (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ)
    M Q hQ hRange hInj hBound hAug hFin hDim

/-- The actual action on the complete original finite carrier. No member,
parameter, phase, weight or packet is reselected: the certified original
cap yields the middle model in each already fixed splice chart. -/
theorem exists_uniform_trinePhysicalSliceInverse_on_original_family
    [Finite ι] (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (κ : ℝ) (hCap : OriginalTrineMiddleCap ε κ) (hδκ : δ < κ) :
    HasUniformOriginalTrinePhysicalSliceInverse A hδ Φ := by
  classical
  let := Fintype.ofFinite ι
  have hEach (b : ι) := exists_originalBranchPhysicalSliceReady A hδ Φ b ε hε hπ hH hRound κ hCap hδκ
  choose M hM N hN hUse using hEach
  let bounds := insert (1 : ℝ) (Finset.univ.image M)
  let necks := insert A.parameter_neck (Finset.univ.image N)
  let Mc := bounds.max' (Finset.insert_nonempty _ _)
  let Nc := necks.max' (Finset.insert_nonempty _ _)
  have hMc : 0 < Mc := zero_lt_one.trans_le
    (Finset.le_max' bounds _ (Finset.mem_insert_self _ _))
  have hMb (b : ι) : M b ≤ Mc := Finset.le_max' bounds _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem M (Finset.mem_univ b)))
  have hNc : A.parameter_neck ≤ Nc :=
    Finset.le_max' necks _ (Finset.mem_insert_self _ _)
  have hNb (b : ι) : N b ≤ Nc := Finset.le_max' necks _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem N (Finset.mem_univ b)))
  exact ⟨Mc,hMc,Nc,hNc,fun b ↦ (hN b).trans (hNb b),
    fun b ↦ OriginalBranchPhysicalSliceReady.large A hδ Φ b (hUse b) (hMb b) (hNb b)⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
