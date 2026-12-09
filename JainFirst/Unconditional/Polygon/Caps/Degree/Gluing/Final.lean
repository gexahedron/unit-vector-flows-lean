module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Assembly
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface

/-!
# GZ for the frozen interface (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9) for the strip body `Z = zOperator σ₀ σ₁ δ`
capped by `inCap R γi (firstInput hn) L δ` and `outCap R γo L' δ`: **`gzIdentity : GZIdentity R V`** (the exact
statement of `Degree/Interface.lean`).

* The two end models are `ci = (Ω, J, Λ₀', Λ₁')`, `co = (Ω, J, Λ₀, Λ₁)`, the strip planes `zPlanes σ₀ σ₁`, the glued
  family the literal `gzPlanes R γi γo σ₀ σ₁ L L'` (its clauses: `Loop.lean`), the loop
  `circleLoop (fun z ↦ (gzPlanes … z).map A) …` (smooth and totally real).
* The generic cap maps of `linear-excision` read only the end chart of a polygon datum on the cap domain;
  `gzCapDatum` is such a datum (zero Hamiltonians, the product structure on one round sphere, the given end chart).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology Manifold

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps JainFirst.DiscSobolev
open AffineEndRadiiCaps

/-- **A polygon datum on a once-punctured domain with a prescribed end chart**: zero Hamiltonians and the
product structure of one round sphere (compatible with its area form). The excision maps read only the end chart. -/
@[expose] def gzCapDatum {dc : Domain 0} (a : StripLikeEnd dc 0) :
    Perturbation (form := sphereProductForm (Fin 1)) dc where
  hamiltonianReal _ _ := 0
  hamiltonianImag _ _ := 0
  smoothReal := contMDiffOn_const
  smoothImag := contMDiffOn_const
  complexStructure _ := V4.potentialProductStructure (Fin 1)
  smoothStructure :=
    (V4.potentialProductStructure (Fin 1)).toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := Native.Slice.Block.productStructure_compatible (Fin 1)
  endChart := Fin.cases a (fun k ↦ Fin.elim0 k)
  separatedEnds := fun i j hij ↦ (hij (by rw [fin_one_eq_zero' i, fin_one_eq_zero' j])).elim

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **GZ** (Seidel (11.9), excision into the closed disc of the host): the exact statement `GZIdentity R V` of the
frozen interface. -/
theorem gzIdentity : GZIdentity R V := by
  intro rk hdim Ω J hJ A hA Λ₀ Λ₁ Λ₀' Λ₁' hd hd' σ₀ σ₁ γi γo L L' δ hL hL' hδ hInvO hInvI
  have lag0 : Ω.IsLagrangian Λ₀ := σ₀.plane_of_le (-1) le_rfl ▸ σ₀.plane_isLagrangian (-1)
  have lag1 : Ω.IsLagrangian Λ₁ := σ₁.plane_of_le (-1) le_rfl ▸ σ₁.plane_isLagrangian (-1)
  have lag0' : Ω.IsLagrangian Λ₀' := γi.plane_of_le (-1) le_rfl ▸ γi.plane_isLagrangian (-1)
  have lag1' : Ω.IsLagrangian Λ₁' := γi.plane_of_ge 1 le_rfl ▸ γi.plane_isLagrangian 1
  let ci : StripTransverseModel V := ⟨Ω, J, Λ₀', Λ₁', hJ, lag0', lag1', hd'⟩
  let co : StripTransverseModel V := ⟨Ω, J, Λ₀, Λ₁, hJ, lag0, lag1, hd⟩
  have hτ := gzShift_pos R
  have h : GZHyp R ci co (zPlanes σ₀ σ₁) L L' δ A :=
    { hcJ := rfl
      hPi := fun b s hs ↦ by rw [zPlanes_of_ge σ₀ σ₁ hs b]; cases b <;> rfl
      hPo := fun b s hs ↦ by rw [zPlanes_of_le σ₀ σ₁ (by linarith) b]; cases b <;> rfl
      hL := hL
      hL' := hL'
      hδ := hδ
      hdim := hdim
      hA := hA }
  have hF : GZFam R ci co γi γo (zPlanes σ₀ σ₁) L L' A (gzPlanes R γi γo σ₀ σ₁ L L') :=
    { body := fun z hz hb hs hs' ↦ gzPlanes_eq_Z R γi γo σ₀ σ₁ hz hb hs hs'
      inp := by
        rintro z (rfl | ⟨hz, hb, hs⟩)
        · exact gzPlanes_puncture_firstInput R γi γo σ₀ σ₁
        · exact gzPlanes_eq_input R γi γo σ₀ σ₁ (by linarith) hz hb hs
      out := by
        rintro z (rfl | ⟨hz, hb, hs⟩)
        · exact gzPlanes_puncture_zero R γi γo σ₀ σ₁
        · exact gzPlanes_eq_output R γi γo σ₀ σ₁ (by linarith) hz hb hs
      hmax := fun z ↦ gzFamily_isMaximalTotallyReal R γi γo σ₀ σ₁ A hJ hdim hA z
      hsm := gzFamily_hasLocalSmoothBases R γi γo σ₀ σ₁ A hJ (by linarith) (by linarith) hdim }
  obtain ⟨h1, h2⟩ := gz_index R h hF (gzCapDatum (inputCapEnd R (firstInput hn)))
    (gzCapDatum (outputCapEnd R)) hInvI hInvO
  exact ⟨h1, gzLoopF R hF, fun z ↦ gzΛ_eq R hF z, h2⟩

end JainFirst.Unconditional.Polygon.Caps.Degree
