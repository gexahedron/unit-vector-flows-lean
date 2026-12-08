module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedMovingFrame
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame

/-! The moving weighted chart and mixed-stage rotation readout use the
same certified transport matrices in all three spherical factors. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

/-- Export the already stored certified transports from the retained
moving chart's own frame, expressed in the mixed-stage matrix API.
Only the presentation of the same matrix is changed. -/
theorem movingFrameRotationData_readMixedStageMatrix
    (v : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (hRot : MovingFrameRotationData v F) :
    let vₚ : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∃ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
      SphereStripCertifiedTails v₀ T₀.matrix ∧ SphereStripCertifiedTails v₁ T₁.matrix ∧
      (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) ∧
      ∀ q, F.matrix q = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix q := by
  intro vₚ v₀ v₁ vD
  obtain ⟨T₀,T₁,Td,hT₀,hT₁,hTd,hMat⟩ := hRot
  have hSphere (u : C(Square,UnitSphere)) (T : SphereStripTransport u) (q : Square) :
      (continuationRetainedCertFrameSphere u T).matrix q =
        (mixedStageCobordismRelativeCertifiedSphereFrame u T).matrix q := rfl
  have hProduct (u : C(Square,D → UnitSphere)) (T : StripProductTransport u) (q : Square) :
      (continuationRetainedCertFrameSphereProduct u T).matrix q =
        (mixedStageCobordismRelativeCertifiedSphereProductFrame u T).matrix q := rfl
  refine ⟨T₀,T₁,Td,hT₀,hT₁,hTd,?_⟩
  intro q
  have hOld : F.matrix q =
      ((ContinuousLinearMap.id ℝ ℂ).prodMap
        (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
          ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
        ((continuationRetainedCertFrameSphereProduct vD Td).matrix q) := hMat q
  rw [hSphere v₀ T₀ q,hSphere v₁ T₁ q,hProduct vD Td q] at hOld
  exact hOld

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingFrameRotationData_readMixedStageMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms movingFrameRotationData_readMixedStageMatrix

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
