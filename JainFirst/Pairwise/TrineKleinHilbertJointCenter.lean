module

public import JainFirst.Pairwise.TrineRelativeJointCenter
public import JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter
import all JainFirst.Pairwise.TrineKleinHilbertAmbientAction
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Joint centres for the actual symmetric Hilbert strip family

The physical joint section and the centred universal-surjectivity theorem
use one original tube, background and coefficient domain. Their two partial
derivatives determine the derivative of that same jointly smooth section.
The resulting centre retains all of these data and its physical equation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Time" => ℝ × TrineProduct
local notation "Jets" => TrineSpatialJetFeatures
local notation "Λ" => HilbertParameters
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- The actual spatial tube and its actual Fredholm derivative extend to a
joint centre for the literal symmetric Hilbert family. Universal
surjectivity is derived from the physical family and escaping-strip
geometry; it is not supplied as a chart hypothesis. -/
theorem exists_trineKleinHilbert_jointCenter
    (pair : Λ → StripData trineProductForm) (b₀ : Λ)
    {input output : HamiltonianChord (pair b₀) globalTrine globalEquators}
    (u : Strip (pair b₀) input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map (pair b₀))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map (pair b₀))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hFred : (S.spatialLinearization background U hU
      (trineSpatialResidualPrincipal u.map (pair b₀))
      (trineSpatialResidualZeroth u.map (pair b₀)) hG hF).IsFredholm)
    (hH : ∀ b, (pair b).hamiltonian = (pair b₀).hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure))
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ Bundle.TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hKI : Icc (0 : ℝ) 1 ×ˢ range trineSpatialInclusion ⊆ interior (K : Set (ℝ × Ambient)))
    (r : ℝ) (hr : 0 < r)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hHeight : ∀ t p, (pair b₀).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (rFrozen : ℝ) (hrFrozen : 0 < rFrozen)
    (hCut : ∀ q : Time, χ (q.1, trineSpatialInclusion q.2) ≠ 0 ↔
      q ∈ trineHeightFreeRegion rFrozen)
    (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      (pair b₀).complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            ((pair b₀).complexStructure.tangentEndomorphism (t, p) v))
    (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      (pair b₀).complexStructure.tangentEndomorphism (t, swapLast p)
        (mfderiv I₃ I₃ swapLast p v) =
          mfderiv I₃ I₃ swapLast p ((pair b₀).complexStructure.tangentEndomorphism (t, p) v))
    (hEscape : ∃ w ∈ Floer.openStrip, stripMap u.map w ∉ frozenEndRegion rFrozen) :
    Nonempty (TrineRelativeJointCenter pair b₀ u δ) := by
  obtain ⟨L, _hL, V, hV, hV₀, hVS, hGj, hFj, hSmooth, hState, _hRaw, _hWeak,
      hPhysical, B, hB, hParam, _hAction⟩ :=
    exists_trineKleinHilbert_physicalJointSection (pair b₀) pair b₀ u T S hTube hmap
      background U hU hDomain hbackground hJet hH hJ C₀ K χ r hCoeff
      ε hε hπ hHeight rFrozen hrFrozen hCut
  let G := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualPrincipal u.map (pair q.1) q.2
  let F := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualZeroth u.map (pair q.1) q.2
  let Q := StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
  let C := S.spatialRelativeSection background U hU b₀ G F hGj hFj L
  have hFred' : (S.spatialLinearization background U hU
      (fun x ↦ G (b₀, x)) (fun x ↦ F (b₀, x))
      (contDiffOn_coeff_freeze b₀ hGj) (contDiffOn_coeff_freeze b₀ hFj)).IsFredholm := hFred
  have hBoth := trineKleinHilbert_universalDerivative_surjective pair b₀ u hu T S hTube hmap
    background U hU (contDiffOn_coeff_freeze b₀ hGj) (contDiffOn_coeff_freeze b₀ hFj)
    hbackground hJet hFred' B hParam hH C₀ hSmooth₀ K χ hχ hKI r hr hCoeff
    ε hε hπ hHeight rFrozen hrFrozen hCut hρ hP hEscape
  have hAt : ContDiffAt ℝ ∞ C ((0 : Q), b₀) := hSmooth.contDiffAt
    ((hV.prod isOpen_univ).mem_nhds
      (show ((0 : Q), b₀) ∈ V ×ˢ univ from ⟨hV₀, mem_univ b₀⟩))
  have hDiff : DifferentiableAt ℝ C ((0 : Q), b₀) := hAt.differentiableAt (by simp)
  have hInl : HasFDerivAt (fun x : Q ↦ (x, b₀)) (ContinuousLinearMap.inl ℝ Q Λ) (0 : Q) :=
    hasFDerivAt_prodMk_left (0 : Q) b₀
  have hInr : HasFDerivAt (fun b : Λ ↦ ((0 : Q), b)) (ContinuousLinearMap.inr ℝ Q Λ) b₀ :=
    hasFDerivAt_prodMk_right (0 : Q) b₀
  have ha : HasFDerivAt (fun x : Q ↦ C (x, b₀))
      ((fderiv ℝ C (0, b₀)).comp (ContinuousLinearMap.inl ℝ Q Λ)) 0 :=
    hDiff.hasFDerivAt.comp 0 hInl
  have hp : HasFDerivAt (fun b : Λ ↦ C (0, b))
      ((fderiv ℝ C (0, b₀)).comp (ContinuousLinearMap.inr ℝ Q Λ)) b₀ :=
    hDiff.hasFDerivAt.comp b₀ hInr
  have hleft := ha.unique hState
  have hright := hp.unique hB
  have hCo : ((fderiv ℝ C (0, b₀)).comp (ContinuousLinearMap.inl ℝ Q Λ)).coprod
      ((fderiv ℝ C (0, b₀)).comp (ContinuousLinearMap.inr ℝ Q Λ)) = fderiv ℝ C (0, b₀) :=
    ContinuousLinearMap.coprod_comp_inl_inr _
  rw [hleft, hright] at hCo
  have hZero : C (0, b₀) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hPhysical 0 hV₀ S.zero_mem_core b₀,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hwS
    have hz : stripResidual (pair b₀) (S.map 0) w = 0 := by
      rw [hmap]
      exact u.equation w hwS
    simpa only [hz, _root_.map_zero, smul_zero, Pi.zero_apply] using hw
  exact ⟨⟨T, background, hJet, S, hTube, hmap, U, hU, hbackground, hDomain,
    V, hV, hV₀, hVS, C, hSmooth, (fun b hb a ↦ hPhysical b hb.1 hb.2 a),
    hZero, hleft.symm ▸ hFred', hCo ▸ hBoth⟩⟩

end JainFirst.Pairwise.TrineAmbient
