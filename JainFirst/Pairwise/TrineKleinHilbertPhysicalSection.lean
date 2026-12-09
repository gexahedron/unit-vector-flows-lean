module

public import JainFirst.Pairwise.TrineSpatialFrozenWindow
public import JainFirst.Pairwise.TrineKleinHilbertActionSupport
public import JainFirst.Pairwise.TrineHeightFrozenEndGraphs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The uncut physical section of the symmetric Hilbert family

The family produced by `exists_trineKleinHilbertFamily` has its literal
cutoff supported off the four frozen height-chord balls. The four-chord
classification supplies the end neighbourhood, and the coefficient
formula proves exact freezing there. Its derivative reads one common
Hilbert direction at all four actual companions; the fixed longitudinal
cutoff is absent from the result.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Time" => ℝ × TrineProduct
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Λ" => HilbertParameters
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- The literal support property of the constructed Hilbert family gives
one genuine physical joint section around each native reference strip.
Both derivatives and the smooth-core residual use that same section. -/
theorem exists_trineKleinHilbert_physicalJointSection
    (base : StripData trineProductForm) (pair : Λ → StripData trineProductForm) (b₀ : Λ)
    {input output : HamiltonianChord (pair b₀) globalTrine globalEquators}
    (u : Strip (pair b₀) input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hH : ∀ b, (pair b).hamiltonian = base.hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure))
    (C₀ : ∀ q : Time, EndAt q.2)
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (r : ℝ)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hHeight : ∀ t p, base.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (rFrozen : ℝ) (hrFrozen : 0 < rFrozen)
    (hCut : ∀ q : Time, χ (q.1, trineSpatialInclusion q.2) ≠ 0 ↔
      q ∈ trineHeightFreeRegion rFrozen) :
    let G := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualPrincipal u.map (pair q.1) q.2
    let F := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualZeroth u.map (pair q.1) q.2
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    ∃ L ≥ (0 : ℝ), ∃ V : Set (StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4),
      IsOpen V ∧ 0 ∈ V ∧ V ⊆ S.region ∧
    ∃ hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
    ∃ hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
      ContDiffOn ℝ ∞ (S.spatialRelativeSection background U hU b₀ G F hG hF L)
        (V ×ˢ (univ : Set Λ)) ∧
      HasFDerivAt
        (fun b ↦ S.spatialRelativeSection background U hU b₀ G F hG hF L (b, b₀))
        (S.spatialLinearization background U hU
          (fun x ↦ G (b₀, x)) (fun x ↦ F (b₀, x))
          (contDiffOn_coeff_freeze b₀ hG) (contDiffOn_coeff_freeze b₀ hF)) 0 ∧
      (∀ b ∈ V, ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ G F hG hF L (b, param) =ᵐ[ν] fun w ↦
          (b.val w).2.1 + S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w) (b.val w).2.2 +
            Real.exp (δ * |w.1|) • S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w)) ∧
      (∀ b ∈ V, ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ G F hG hF L (b, param) = 0 →
        ∀ᵐ w ∂ν, SpatialStripTube.coordinateWeakDerivative b w (1, 0) +
          S.pairPrincipalInFrame (pair param) w (S.fullBoundedValue b w)
            (SpatialStripTube.coordinateWeakDerivative b w (0, 1)) +
          S.pairZerothResidualInFrame (pair param) w (S.fullBoundedValue b w) = 0) ∧
      (∀ b ∈ V, b ∈ S.core → ∀ param : Λ,
        S.spatialRelativeSection background U hU b₀ G F hG hF L (b, param) =ᵐ[ν] fun w ↦
          Real.exp (δ * |w.1|) • S.frame b w (stripResidual (pair param) (S.map b) w)) ∧
      ∃ B : Λ →L[ℝ] StripLp (E := Fibre) 4,
        HasFDerivAt
          (fun param ↦ S.spatialRelativeSection background U hU b₀ G F hG hF L (0, param))
          B b₀ ∧
        (∀ a : Λ, B a =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
          fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b₀ a) ∧
        ∀ a : Λ, B a =ᵐ[ν] fun w ↦
          let q : Time := (w.2, S.tube (w, 0))
          let C : End := C₀ q + trineKleinHilbertCoefficient K χ (θ b₀) q
          Real.exp (δ * |w.1|) •
            ∑ i : Fin 4, trineKleinHilbertResidualAction base χ S w C i
              (smoothAmbientHilbertMap K (fderiv ℝ θ b₀ a)
                (trineKleinHilbertAmbientCompanion q i)) := by
  have hH' (b : Λ) : (pair b).hamiltonian = (pair b₀).hamiltonian :=
    (hH b).trans (hH b₀).symm
  have hHeight' : ∀ t p, (pair b₀).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p := by
    intro t p
    rw [hH b₀, hHeight]
  have hCutOff (q : Time) (hq : q ∉ trineHeightFreeRegion rFrozen) :
      χ (q.1, trineSpatialInclusion q.2) = 0 :=
    not_ne_iff.mp (fun h ↦ hq ((hCut q).mp h))
  have hFrozen (b : Λ) (q : Time) (hq : q ∈ trineHeightFrozenOpenRegion rFrozen) :
      (pair b).complexStructure.tangentEndomorphism q =
        (pair b₀).complexStructure.tangentEndomorphism q := by
    have hqO : q ∉ trineHeightFreeRegion rFrozen := fun h ↦
      Set.disjoint_left.mp (disjoint_trineHeightFrozenOpenRegion_freeRegion rFrozen) hq h
    have hZero (a : Λ) : trineKleinHilbertCoefficient K χ a q = 0 :=
      trineKleinHilbertCoefficient_eq_zero_of_not_mem K χ a
        (ambientAntipode_mem_trineHeightFreeRegion rFrozen)
        (swapLast_mem_trineHeightFreeRegion rFrozen) hCutOff q hqO
    rw [(hCoeff b q).2, (hCoeff b₀ q).2, hZero, hZero]
  obtain ⟨L, hL, V, hV, h0, hSub, hG, hF, hSmooth, hState, hRaw, hWeak, hPhysical, B, hB, hAE⟩ :=
    exists_trineSpatial_physicalJointSection pair b₀ u T S hTube background U hU hmap
      hDomain hbackground hJet hH' hJ (isOpen_trineHeightFrozenOpenRegion rFrozen)
      (trineHeight_endGraphs_mem_frozenOpenRegion (pair b₀) ε hHeight' hε hπ
        rFrozen hrFrozen u) hFrozen
  refine ⟨L, hL, V, hV, h0, hSub, hG, hF, hSmooth, hState, hRaw, hWeak, hPhysical, B, hB, hAE, fun a ↦ ?_⟩
  filter_upwards [hAE a] with w hw
  rw [hw, fderiv_trineKleinHilbert_pairZerothResidual_ambient_sum
    base C₀ K χ r pair hH hCoeff S w b₀ a]

end JainFirst.Pairwise.TrineAmbient
