module

public import JainFirst.Floer.RoundDiscProductEquatorCircleTangent
public import JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
import all JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductConstantEquator

/-! Read the actual `BraneData.TangentAt` in the exact physical product frame. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2 JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iₑ" => (𝓡 1)
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Iₕ" => ModelWithCorners.prod Iₜ Iₑ
local notation "e" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))
local notation "ι" => (Subtype.val : TrineLevel → TrineProduct)
local notation "L" => roundTrineEquatorEndpointBrane

private theorem hInjective_e : Injective e := TiltedTorus.sphereCoordinates.injective.comp
  (OnePoint.coe_injective.comp Subtype.val_injective)

/-- The embedded product tangent has precisely the two embedded physical
factor derivatives, for the actual native brane presentation. -/
theorem roundTrineEquatorEndpointBrane_tangentAt (y : TrineLevel × Circle)
    (v : TangentSpace Iₚ (ι y.1, e y.2)) :
    BraneData.TangentAt L (ι y.1, e y.2) v ↔
      v.1 ∈ (mfderiv Iₜ triangleModel ι y.1).range ∧
      v.2 ∈ (mfderiv Iₑ (𝓡 2) e y.2).range := by
  let D₁ := mfderiv Iₜ triangleModel ι y.1
  let D₂ := mfderiv Iₑ (𝓡 2) e y.2
  have hι := (isLagrangianEmbedding_trineLevel.isImmersion.contMDiff y.1).mdifferentiableAt (by simp)
  have he := (contMDiff_roundDiscEquatorEndpointBrane y.2).mdifferentiableAt (by simp)
  have hD : mfderiv Iₕ Iₚ (Prod.map ι e) y = D₁.prodMap D₂ := by
    rw [mfderiv_prodMap hι he]
  have hT : v ∈ BraneData.tangent L y ↔ v.1 ∈ D₁.range ∧ v.2 ∈ D₂.range := by
    change v ∈ (mfderiv Iₕ Iₚ (Prod.map ι e) y).range ↔ _
    rw [hD]
    change (∃ x : TangentSpace Iₜ y.1 × TangentSpace Iₑ y.2, (D₁ x.1, D₂ x.2) = v) ↔ (∃ x₁, D₁ x₁ = v.1) ∧ (∃ x₂, D₂ x₂ = v.2)
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x.1, congrArg Prod.fst hx⟩, ⟨x.2, congrArg Prod.snd hx⟩⟩
    · rintro ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩
      exact ⟨(x₁, x₂), Prod.ext h₁ h₂⟩
  refine Iff.trans ?_ hT
  constructor
  · rintro ⟨p, hp, w, hw, hwv⟩
    have heq : p = y := Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (hInjective_e (congrArg Prod.snd hp))
    subst p
    change w = v at hwv
    exact hwv ▸ hw
  · intro hv
    exact ⟨y, rfl, ⟨v, hv, rfl⟩⟩

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" => roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "K" => closedBall (0 : ℂ) 1

/-- The boundary condition of the actual completed native product reads
exactly the declared curved product brane tangent, in its actual frame. -/
theorem roundTrineEquatorNativeFrame_tangentAt (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (x : W(i))
    (h₁ : (E(i) x).1 ∈ d.U) (h₂ : (E(i) x).2 ∈ roundDiscEquatorNativeRegion hq) (w : Circle)
    (v : TangentSpace Iₚ (m(hq,d,a) x ((circleInclusion w : K) : ℂ))) :
    roundTrineEquatorNativeFrame hq i d a x ((circleInclusion w : K) : ℂ) v ∈
        (roundTrineAmbientPlanes i w).prod (roundDiscEquatorNativePlanes w) ↔
      BraneData.TangentAt L (m(hq,d,a) x ((circleInclusion w : K) : ℂ)) v := by
  let z : K := circleInclusion w
  let p := m(hq,d,a) x (z : ℂ)
  let c := (roundDiscEquatorModelLinear (roundDiscEquatorNativeValue hq (E(i) x).2 z)).re
  obtain ⟨hp, ht⟩ := roundTrineEquatorNativeFrame_boundary hq i d a x h₁ h₂ w
  let y : TrineLevel × Circle := (⟨p.1, hp⟩, roundDiscEquatorCircleCurve a c)
  have hY : (ι y.1, e y.2) = p := Prod.ext rfl ((roundDiscEquatorCircleCurve_embed a c).trans
    (roundDiscEquatorNativeMap_real_boundary hq a (E(i) x).2 w).symm)
  have hB := roundTrineEquatorEndpointBrane_tangentAt y v
  have hT := ht v
  have hR : (mfderiv Iₑ (𝓡 2) e y.2).range =
      (mfderiv 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ (roundDiscEquatorRealPoint a s).val) c).range :=
    (roundDiscEquatorRealPoint_tangent_range a c).symm
  have hPoint : BraneData.TangentAt L (ι y.1, e y.2) v = BraneData.TangentAt L p v :=
    congrArg (fun k : TrineProduct × UnitSphere ↦
      BraneData.TangentAt L k (v : RoundTrineAmbientModel × EuclideanSpace ℝ (Fin 2))) hY
  apply hT.trans
  change (v.1 ∈ (mfderiv Iₜ triangleModel ι y.1).range ∧
    v.2 ∈ (mfderiv 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ (roundDiscEquatorRealPoint a s).val) c).range) ↔
    BraneData.TangentAt L p v
  rw [← hR]
  exact hB.symm.trans (Iff.of_eq hPoint)

end JainFirst.NativeInterface.V2
