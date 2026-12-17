module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingRotationCertificateBridge
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHEndFrames

/-! The selected certified rotation already determines the native complex
readout, constant area form, and planar-shear commutation needed by the
paired analytic comparison. Nothing here changes the physical frame. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 _root_.JainFirst.Pairwise GraphTrace Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

/-- All round-reference readbacks for the same selected moving frame are
obtained from its literal product matrix, at the same physical end. -/
theorem exists_finiteH_roundFrameReadback
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T u))
    (hRotation : MovingFrameRotationData (finiteHTaperedCenter W forward T u) F)
    (hStat : ∀ d t, u (face d,t) = u (face d,chordStart)) :
    let v := finiteHTaperedCenter W forward T u
    ∃ (eRaw : Fibre ≃L[ℝ] Raw) (hRound : mixedStageCobordismRelativeRoundReadout D F eRaw),
      (∀ q x y, (ωE).eval₂ (v q) (F.frame q x) (F.frame q y) = (ωE).eval₂ (v (mid,mid)) x y) ∧
      (∀ d g w, (F.frame (face d,chordStart) (continuationIndexFibreShear g w) : Fibre) =
        continuationIndexFibreShear g (F.frame (face d,chordStart) w)) ∧
      ∀ d t, mixedStageCobordismRelativeComplexFrame D F eRaw hRound (face d,t) =
        mixedStageCobordismRelativeComplexFrame D F eRaw hRound (face d,mid) := by
  intro v
  obtain ⟨T₀,T₁,Td,_hT₀,_hT₁,hTd,hMat⟩ := movingFrameRotationData_readMixedStageMatrix v F hRotation
  let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
  let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
  let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
  let G := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td
  let eRaw := mixedStageCobordismRelativeFixedModel D v₀ v₁ f
  have hF (q : Square) (y : Fibre) : (F.frame q y : Fibre) = (G.frame q y : Fibre) := by
    let A := mfderiv Model 𝓘(ℝ,Ambient) incl (v q)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v q)
    change A (F.frame q y) = A (G.frame q y)
    calc
      _ = F.matrix q y := (F.matrix_eq q y).symm
      _ = G.matrix q y := DFunLike.congr_fun (hMat q) y
      _ = _ := G.matrix_eq q y
  have hRound : mixedStageCobordismRelativeRoundReadout D F eRaw := by
    intro q z
    change mixedStageCobordismRelativeComplexCoordinateFrame D (v q)
        (F.frame q (eRaw.symm (Complex.I • z))) =
      Complex.I • mixedStageCobordismRelativeComplexCoordinateFrame D (v q) (F.frame q (eRaw.symm z))
    rw [hF q (eRaw.symm (Complex.I • z)),hF q (eRaw.symm z)]
    exact mixedStageCobordismRelativeProductRotationFrame_roundReadout D c v₀ v₁ f T₀ T₁ Td q z
  refine ⟨eRaw,hRound,?_,?_,?_⟩
  · intro q x y
    rw [hF q x,hF q y]
    exact mixedStageCobordismRelativeProductRotationFrame_area D c v₀ v₁ f T₀ T₁ Td q x y
  · intro d g w
    rw [hF (face d,chordStart) (continuationIndexFibreShear g w),hF (face d,chordStart) w]
    exact selectedProductRotation_commutes_planarIndexShear c v₀ v₁ f T₀ T₁ Td
      (face d,chordStart) g w
  · intro d t
    exact finiteH_rawComplexFrame_const_on_physicalEnd W forward d T u
      (u (face d,chordStart)) (hStat d) F eRaw hRound T₀ T₁ Td hTd hMat t mid

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_roundFrameReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_roundFrameReadback

end JainFirst.Unconditional.ContinuationActualIndexAttachment
