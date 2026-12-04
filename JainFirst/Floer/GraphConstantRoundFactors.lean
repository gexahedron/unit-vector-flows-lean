module

public import JainFirst.Floer.GraphConstantDiscTube
public import JainFirst.J0TriangleTameness
public import JainFirst.Antidiagonal
public import JainFirst.J0SplitDiscs
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Native.SliceBlockGeometry
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual inactive trine and antidiagonal disc factors

The constant factors in the product-disc argument use the original
embedded Lagrangians and their literal tangent images.  Their native
tubes are constructed here from those embeddings; no constant-factor
chart, value extension, or completed realization is an input.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The literal embedded tangent image at an inactive trine value. -/
def graphConstantTrinePlanes (p : TrineLevel) (_ : ℂ) :
    Submodule ℝ (F × F × F) :=
  (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) p).range

/-- Every actual trine point supplies its constant native-disc tube and
the original trine boundary condition on the whole open neighbourhood. -/
theorem exists_graphConstantTrineDiscTube (hq : 2 < q) (p : TrineLevel) :
    let W := RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphConstantTrinePlanes p)
    ∃ (U core : Set W) (m : W → ℂ → TrineProduct),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun _ ↦ p.val) ∧
      TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W) W.subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, m x w ∈ triangle) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (m x) closedDisc := by
  let : Nonempty TrineLevel := ⟨p⟩
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hTR := isLagrangianEmbedding_trineLevel.isTotallyRealEmbedding triangleProductStructure_tames
  obtain ⟨U, core, m, hU, h0, hcU, hd, hm0, htube, hboundary, hcore⟩ :=
    exists_graphConstantDiscTube_of_totallyReal (I := triangleModel) (I' := Iₜ)
      (e.prodCongr (e.prodCongr e)) hq
      (triangleProductStructure.toContMDiff ⊤)
      (Subtype.val : TrineLevel → TrineProduct) hTR p
  refine ⟨U, core, m, hU, h0, hcU, hd, hm0, htube, ?_, hcore⟩
  intro x hx w
  obtain ⟨y, hy⟩ := hboundary x hx w
  change trineMomentCoordinates (m x w) = 0
  rw [← hy]
  exact y.property

/-- The literal tangent image of the round antidiagonal embedding. -/
def graphConstantAntidiagonalPlanes (p : UnitSphere) (_ : ℂ) : Submodule ℝ (F × F) :=
  (mfderiv (𝓡 2) I₂ (fun x : UnitSphere ↦ (x, -x)) p).range

private theorem graphAntidiagonalRoundStructure_tames :
    (sphereAreaForm.prod sphereAreaForm).Tames
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure) := by
  rw [SmoothTwoForm.tames_iff]
  intro p v hv
  rw [discProductStructure_apply, SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  have hpos (x : UnitSphere) (w : TangentSpace (𝓡 2) x) (hw : w ≠ 0) :
      0 < sphereAreaForm.eval₂ x w (TiltedTorus.sphereStructure x w) :=
    SmoothTwoForm.tames_iff.mp Native.Slice.Block.sphere_compatible.tames x w hw
  have hnonneg (x : UnitSphere) (w : TangentSpace (𝓡 2) x) :
      0 ≤ sphereAreaForm.eval₂ x w (TiltedTorus.sphereStructure x w) := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos x w hw).le
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun h₂ ↦ hv (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (hnonneg p.1 v.1) (hpos p.2 v.2 h₂)
  · exact add_pos_of_pos_of_nonneg (hpos p.1 v.1 h₁) (hnonneg p.2 v.2)

/-- Every actual antidiagonal point supplies its constant native tube,
including the coupled boundary condition in both physical sphere factors. -/
theorem exists_graphConstantAntidiagonalDiscTube (hq : 2 < q) (p : UnitSphere) :
    let W := RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphConstantAntidiagonalPlanes p)
    ∃ (U core : Set W) (m : W → ℂ → UnitSphere × UnitSphere),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun _ ↦ (p, -p)) ∧
      TubularChartRealization (I := I₂) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W) W.subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, (m x w).2 = -(m x w).1) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I₂ ∞ (m x) closedDisc := by
  have hTR := isLagrangianEmbedding_antidiagonal.isTotallyRealEmbedding
    graphAntidiagonalRoundStructure_tames
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  obtain ⟨U, core, m, hU, h0, hcU, hd, hm0, htube, hboundary, hcore⟩ :=
    exists_graphConstantDiscTube_of_totallyReal
      (e.prodCongr e) hq
      ((discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure).toContMDiff ⊤)
      (fun x : UnitSphere ↦ (x, -x)) hTR p
  refine ⟨U, core, m, hU, h0, hcU, hd, hm0, htube, ?_, hcore⟩
  intro x hx w
  obtain ⟨y, hy⟩ := hboundary x hx w
  exact hy ▸ rfl

end JainFirst.NativeInterface.V2
