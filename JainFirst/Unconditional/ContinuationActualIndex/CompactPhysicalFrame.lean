module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactRestore
public import JainFirst.Floer.V4.PairExistence.StripProductCommonComplexFrames
public import JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
public import JainFirst.LabelledSquareDenseMaslovEvaluation

/-! Extending complex frames in the native sphere-product tangent bundle, including the two whole chord faces. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Bundle Pairwise.TrineAmbient
open scoped TauCeti.ComplexManifold
local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
variable {n : ℕ}


variable (a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (D → ℂ))
  {X Y : (ChordInterval × ChordInterval) → EuclideanSpace ℂ (Fin n) ≃L[ℝ] (D → EuclideanSpace ℝ (Fin 2))}
  {P R : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  {E F : Bool → ChordInterval → EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)}
  (hX : Reads u X P E) (hY : Reads v Y R F)

include hX in
theorem inverse_complex (q : Square) (y : Fibre) :
    (X q).symm (modelStructure (u := u) y) = Complex.I • (X q).symm y := by
  apply (X q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,hX.2.1,ContinuousLinearEquiv.apply_symm_apply]

def physical (a : H n ≃L[ℂ] FC) (hX : Reads u X P E) (q : Square) : FC ≃L[ℂ] FC :=
  complexTangentFrame T ((X q).symm.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines (X q).symm (inverse_complex hX q) a) q

theorem physical_apply (q : Square) (x : FC) :
    physical T a hX q x =
      sphereProductComplexCoordinateFrame D (u q) (T.tangentFromModel q (X q (a.symm x))) := by
  rw [physical,complexTangentFrame_apply]
  rfl

theorem continuous_physical :
    Continuous (fun z : Square × FC ↦ (⟨u z.1,physical T a hX z.1 z.2⟩ : (Core).TotalSpace)) := by
  let e := stripModelComplexCoordinates u
  have hc : Continuous (fun z : Square × FC ↦ (z.1,e (X z.1 (a.symm z.2)))) :=
    continuous_fst.prodMk (e.continuous.comp
      ((hX.1.comp continuous_fst).clm_apply (a.symm.continuous.comp continuous_snd)))
  have ht := continuous_complexTangentFrame_totalSpace T e (stripModelComplexCoordinates_intertwines u)
  refine (ht.comp hc).congr fun z ↦ ?_
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change complexTangentFrame T e (stripModelComplexCoordinates_intertwines u) z.1
      (e (X z.1 (a.symm z.2))) = physical T a hX z.1 z.2
    rw [complexTangentFrame_apply,e.symm_apply_apply,physical_apply]

theorem determinant_same (q : Square) (hp : u q = v q)
    (h : ∀ x, (T.tangentFromModel q (X q x) : Fibre) = (S.tangentFromModel q (Y q x) : Fibre)) :
    squaredDeterminantFrame Core u (physical T a hX) (continuous_physical T a hX) q =
      squaredDeterminantFrame Core v (physical S a hY) (continuous_physical S a hY) q := by
  have he : physical T a hX q = physical S a hY q := by
    apply ContinuousLinearEquiv.ext
    funext x
    rw [physical_apply,physical_apply,h,hp]
  apply TotalSpace.ext
  · exact hp
  · apply heq_of_eq
    change LinearMap.det ((physical T a hX q).toLinearEquiv : FC →ₗ[ℂ] FC) ^ 2 =
      LinearMap.det ((physical S a hY q).toLinearEquiv : FC →ₗ[ℂ] FC) ^ 2
    rw [he]


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
