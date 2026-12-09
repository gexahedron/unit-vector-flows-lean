module

public import JainFirst.Pairwise.TrineSpatialMaslovRoundPrincipal
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
public import TauCeti.LinearAlgebra.Complex.Module
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all TauCeti.LinearAlgebra.Complex.Module

/-!
# Actual extending round complex frames of the block determinant bundles

The round readout is obtained by the canonical compatible gauge at time one,
then the literal indexed tangent differential and the fixed round sphere
coordinates. It extends on the entire compact square, and on common chord
faces it is literally the same for both strips after comparing actual
normalized tangent readouts.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "F" => Fin 3 → ℂ
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Jround" => potentialProductStructure (Fin 3)

/-- The fixed complex change of norm from Euclidean to indexed coordinates. -/
abbrev trineMaslovComplexModel : H ≃L[ℂ] F :=
  (WithLp.linearEquiv 2 ℂ F).toContinuousLinearEquiv

variable (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
  (hAc : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap)
  (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)

/-- The entire canonical symplectic homotopy to the actual round structure. -/
def trineMaslovRoundGauge : I × Q → H ≃L[ℝ] H :=
  trineMaslovCompatibleGauge form hform (trineMaslovRoundPrincipalMap f T A hAc)
    (trineMaslovRoundPrincipal_compatible f A form hAω)

theorem continuous_trineMaslovRoundGauge :
    Continuous fun z ↦ (trineMaslovRoundGauge f T A hAc form hform hAω z : H →L[ℝ] H) :=
  continuous_trineMaslovCompatibleGauge form hform _ _

theorem trineMaslovRoundGauge_area (z : I × Q) (v w : H) :
    form (trineMaslovRoundGauge f T A hAc form hform hAω z v)
      (trineMaslovRoundGauge f T A hAc form hform hAω z w) = form v w :=
  trineMaslovCompatibleGauge_area form hform _ _ z v w

theorem trineMaslovRoundGauge_zero (q : Q) :
    trineMaslovRoundGauge f T A hAc form hform hAω (0, q) = ContinuousLinearEquiv.refl ℝ H :=
  trineMaslovCompatibleGauge_zero form hform _ _ q

local notation "G₁" q:max => trineMaslovRoundGauge f T A hAc form hform hAω (1, q)
local notation "K" q:max => trineMaslovIndexedFrame f A q
local notation "u" => trineSpatialIndexedMap f

private theorem trineMaslovRoundGauge_symm_I (q : Q) (v : H) :
    (G₁ q).symm (Complex.I • v) = trineMaslovRoundPrincipal f A q ((G₁ q).symm v) := by
  apply (G₁ q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h := trineMaslovCompatibleGauge_one_intertwines form hform
    (trineMaslovRoundPrincipalMap f T A hAc) (trineMaslovRoundPrincipal_compatible f A form hAω) q
      ((G₁ q).symm v)
  change (G₁ q) (trineMaslovRoundPrincipal f A q ((G₁ q).symm v)) = Complex.I • (G₁ q) ((G₁ q).symm v) at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

def trineMaslovRoundFrameReal (q : Q) : F ≃L[ℝ] F := by
  let e₁ : F ≃L[ℝ] H := (trineMaslovComplexModel.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let e₂ : H ≃L[ℝ] H := (G₁ q).symm
  let e₃ : H ≃L[ℝ] V := K q
  let e₄ : V ≃L[ℝ] F := sphereProductComplexCoordinateFrame (Fin 3) (u q)
  exact ((e₁.trans e₂).trans e₃).trans e₄

theorem trineMaslovRoundFrameReal_I (q : Q) (x : F) :
    trineMaslovRoundFrameReal f T A hAc form hform hAω q (Complex.I • x) =
      Complex.I • trineMaslovRoundFrameReal f T A hAc form hform hAω q x := by
  change sphereProductComplexCoordinateFrame (Fin 3) (u q)
    ((K q) ((G₁ q).symm (trineMaslovComplexModel.symm (Complex.I • x)))) =
      Complex.I • sphereProductComplexCoordinateFrame (Fin 3) (u q)
        ((K q) ((G₁ q).symm (trineMaslovComplexModel.symm x)))
  rw [map_smul, trineMaslovRoundGauge_symm_I, trineMaslovRoundPrincipal_apply,
    ContinuousLinearEquiv.apply_symm_apply, sphereProductComplexCoordinateFrame_intertwines]

/-- The round complex extending frame, in the actual block tangent core. -/
def trineMaslovRoundComplexFrame (q : Q) : F ≃L[ℂ] F :=
  (LinearEquiv.ofBijective
    ((trineMaslovRoundFrameReal f T A hAc form hform hAω q).toLinearMap.complexOfMapISmul
      (trineMaslovRoundFrameReal_I f T A hAc form hform hAω q))
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      exact (trineMaslovRoundFrameReal f T A hAc form hform hAω q).bijective)).toContinuousLinearEquiv

theorem trineMaslovRoundComplexFrame_apply (q : Q) (x : F) :
    trineMaslovRoundComplexFrame f T A hAc form hform hAω q x =
      sphereProductComplexCoordinateFrame (Fin 3) (u q)
        ((K q) ((G₁ q).symm (trineMaslovComplexModel.symm x))) := by
  unfold trineMaslovRoundComplexFrame
  change ((trineMaslovRoundFrameReal f T A hAc form hform hAω q).toLinearMap.complexOfMapISmul
    (trineMaslovRoundFrameReal_I f T A hAc form hform hAω q)) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

/-- The round complex frame is continuous in the actual block complex tangent
bundle through both compactified strip ends. -/
theorem continuous_trineMaslovRoundComplexFrame_totalSpace :
    Continuous (fun z : Q × F ↦ (⟨u z.1, trineMaslovRoundComplexFrame f T A hAc form hform hAω z.1 z.2⟩ :
      blockComplexTangentCore.TotalSpace)) := by
  let g : C(Q × F, P) := ⟨fun z ↦ u z.1, (u).continuous.comp continuous_fst⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, F) (Fin 3 → OnePoint ℂ))
    ⟨potentialSphereCoordinates (Fin 3), (potentialSphereCoordinates (Fin 3)).continuous⟩ g
    (fun z ↦ trineMaslovRoundComplexFrame f T A hAc form hform hAω z.1 z.2)).2
  have hC : Continuous fun q ↦ (G₁ q : H →L[ℝ] H) :=
    (continuous_trineMaslovRoundGauge f T A hAc form hform hAω).comp
      (continuous_const.prodMk continuous_id)
  have hI := continuous_trineMaslov_equiv_symm (fun q : Q ↦ G₁ q) hC
  have hc : Continuous fun z : Q × F ↦ (z.1, (G₁ z.1).symm (trineMaslovComplexModel.symm z.2)) :=
    continuous_fst.prodMk ((hI.comp continuous_fst).clm_apply
      (trineMaslovComplexModel.symm.continuous.comp continuous_snd))
  have hK := (continuous_trineMaslovIndexedFrame_totalSpace f T A hAc).comp hc
  have hD := (potentialSphereCoordinates (Fin 3)).contMDiff.continuous_tangentMap (by simp)
  have h := (TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ)
      (Fin 3 → OnePoint ℂ)).symm.continuous.comp (hD.comp hK)
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap, TangentBundle.restrictScalarsHomeomorph_symm_apply]
  apply congrArg (fun x : F ↦ (⟨potentialSphereCoordinates (Fin 3) (u z.1), x⟩ :
    (tangentBundleCore 𝓘(ℂ, F) (Fin 3 → OnePoint ℂ)).TotalSpace))
  rw [trineMaslovRoundComplexFrame_apply, sphereProductComplexCoordinateFrame_apply]
  rfl

end JainFirst.Pairwise.TrineAmbient
