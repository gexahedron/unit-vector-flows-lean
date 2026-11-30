module

public import JainFirst.Floer.AffinePositiveStructureGluing
public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.Floer.AffinePositivePathInverse
import all JainFirst.Floer.SewingGaugeInverseFamilies
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineEdgeRelative

/-! Actual inverse affine gauges over the moving positive body families. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.CayleyEnds MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "D" => (fun p : B ↦ T.bodyDomains hT (Prod.snd p))
local notation "Tᵦ" => (fun p : B ↦ T.withComponentDomains (D p))
local notation "hᵦ" => (fun p : B ↦ withComponentDomains_valid hT (D p))

/-- The original affine inverse formula evaluated on the actual varying marked body. -/
def affineBodyPathInverse (v : Fin (T.edges + 1)) (u : B × ℂ) : ℂ :=
  (Tᵦ u.1).affinePathInverse (hᵦ u.1) v u

theorem affineBodyPathInverse_eq_actual (v : Fin (T.edges + 1)) (p : B) (hp : SewingPositive p)
    {y : ℂ} (hy : y ∈ ((Tᵦ p).affineParentDomain (hᵦ p) p hp).surface) :
    T.affineBodyPathInverse hT v (p,y) =
      (((Tᵦ p).affineContract (hᵦ p) p (fun e ↦ (hp e).le)).gauge v).invFun y :=
  (Tᵦ p).affinePathInverse_eq_actual (hᵦ p) p hp v hy

theorem affineBodyPathInverse_mem_surface (v : Fin (T.edges + 1)) (p : B) (hp : SewingPositive p)
    {y : ℂ} (hy : y ∈ ((Tᵦ p).affineParentDomain (hᵦ p) p hp).surface) :
    T.affineBodyPathInverse hT v (p,y) ∈ (D p v).surface :=
  (Tᵦ p).affinePathInverse_mapsTo_surface (hᵦ p) v ⟨hp,hy⟩

/-- Inverse parametrization is jointly smooth in positive gluing parameters, actual moving
body parameters, and the source point, including the two closed boundary arcs. -/
theorem affineBodyPathInverse_contDiffAt (v : Fin (T.edges + 1)) (p : B) (hp : SewingPositive p)
    {y : ℂ} (hy : y ∈ ((Tᵦ p).affineParentDomain (hᵦ p) p hp).surface) :
    ContDiffAt ℝ ∞ (T.affineBodyPathInverse hT v) (p,y) := by
  by_cases hE : T.edges = 0
  · have he : T.affineBodyPathInverse hT v = (Prod.snd : B × ℂ → ℂ) := by
      funext u
      rw [affineBodyPathInverse, affinePathInverse, ite_eq_left (show (Tᵦ u.1).edges = 0 from hE)]
    rw [he]
    exact contDiffAt_snd
  · let P (u : B) := (Tᵦ u).affinePathCoefficients (hᵦ u) u.1 v
    have he : T.affineBodyPathInverse hT v = fun u : B × ℂ ↦
        (D u.1 v).puncture 0 * inverseAffineOnDisc (P u.1).1 (P u.1).2 u.2 := by
      funext u
      rw [affineBodyPathInverse, affinePathInverse, ite_eq_right (show (Tᵦ u.1).edges ≠ 0 from hE), outputFrame_invFun_eq]
      rfl
    rw [he]
    have hw (w : Fin (T.edges + 1)) : 0 < T.movingAssembledWidth hT D Prod.fst w p :=
      movingAssembledWidth_pos T hT D Prod.fst w p (fun e ↦ (hp e).le)
    have hP : ContDiffAt ℝ ∞ P p := contDiffAt_movingPathCoefficients T hT D Prod.fst p
      (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount) hw v
    have hPos : 0 < (P p).1 := (Tᵦ p).affinePathScale_pos (hᵦ p) p hp v
    have h1 := affineParent_ne_one (Tᵦ p) (hᵦ p) p hp (show (Tᵦ p).edges ≠ 0 from hE) hy
    have hV := affineInverse_contDiffAt (p := (p,y))
      (m := fun u ↦ (P u).1) (b := fun u ↦ (P u).2) hP.fst hP.snd hPos hy.1 h1
    have hθ : ContDiffAt ℝ ∞ (fun u : B ↦ (D u v).angle 0) p :=
      contDiffAt_pi.mp (affineBody_angleFamily_smooth T hT v).contDiffAt 0
    have hMark : ContDiffAt ℝ ∞ (fun u : B ↦ (D u v).puncture 0) p :=
      (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp p
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hθ).mul contDiffAt_const)
    exact (hMark.comp (p,y) contDiffAt_fst).mul hV

end JainFirst.NativeInterface.V2.DomainTree

