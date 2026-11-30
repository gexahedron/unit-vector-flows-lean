module

public import JainFirst.Floer.PolygonBlockSeedActions
public import JainFirst.Floer.PolygonBlockSeedSourceFeatures
public import JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters
import all JainFirst.Floer.PolygonHamiltonianDirection

import JainFirst.NativeInterface.PolygonSmoothCore

import all JainFirst.Floer.PolygonBlockSeedActions

/-! The selected singleton derivative is the literal full native residual
slope, computed in the original weighted completed target. -/

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {σ : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "P" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "Field" => C^∞⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯
local notation "R" => PolygonLp (V := B) S p

set_option maxHeartbeats 1800000 in
/-- A full Hamiltonian covector changes the same physical residual by the
exact difference of the two Hamiltonian source slots. -/
theorem polygonBlockSeedResidual_affine
    (hn : 2 ≤ n) (Q Q' : PolygonData d σ) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (f : Field) (t : ℝ) {z : ℂ} (hz : z ∈ d.surface)
    (hJ : Q'.complexStructure z = Q.complexStructure z)
    (hK : ∀ x v, Q'.hamiltonianForm z x v = Q.hamiltonianForm z x v +
      t * blockSeedHamiltonian n (fun ζ y ↦ f ((ζ : OnePoint ℂ),y)) d z x v) :
    frame z (Q'.residualAlong u z (S.first z)) =
      frame z (Q.residualAlong u z (S.first z)) + t • polygonBlockSeedAction d S Q u frame f z := by
  let η (ζ : ℂ) (x : M) := f ((ζ : OnePoint ℂ),x)
  let K (v : ℂ) (x : M) := blockSeedHamiltonian n η d z x v
  let a := S.first z
  have hD (v : ℂ) : MDifferentiableAt I 𝓘(ℝ) (K v) (u z) := by
    let ζ := polygonBlockSeedCoordinate d hn z
    let b := polygonBlockSeedDirection d hn (fun _ ↦ v) z
    have hEq : K v = fun x ↦ f ((ζ : OnePoint ℂ),x) b :=
      funext fun x ↦ blockSeedHamiltonian_eq_sourceFeatures d hn η (fun _ ↦ v) z x
    rw [hEq]
    exact (((f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).clm_apply
      contMDiff_const).mdifferentiable (by simp)) _
  have hSlot (v : ℂ) : (fun x ↦ Q'.hamiltonianForm z x v) =
      (fun x ↦ Q.hamiltonianForm z x v) + t • K v :=
    funext (fun x ↦ hK x v)
  change frame z (Q'.residualAlong u z a) = frame z (Q.residualAlong u z a) + _
  simp only [PolygonData.residualAlong,PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm _ _ hz,
    hJ,hSlot a,hSlot (Complex.I*a)]
  rw [σ.hamiltonianVectorField_add_smul (Q.hamiltonianForm_mdifferentiableAt hz a (u z)) (hD a),
    σ.hamiltonianVectorField_add_smul (Q.hamiltonianForm_mdifferentiableAt hz (Complex.I*a) (u z)) (hD _)]
  change frame z _ = frame z _ + t • frame z
    (Q.complexStructure z (u z) (σ.hamiltonianVectorField (K a) (u z)) -
      σ.hamiltonianVectorField (K (Complex.I * a)) (u z))
  simp only [map_sub,map_add,map_smul]
  module

set_option maxHeartbeats 2000000 in
/-- The affine completed section's actual singleton slopes are obtained from
its exact values at the two physical parameters. The resulting representative
is the original framed weighted Hamiltonian contribution. -/
theorem polygonBlockSeedParameterSingleton_ae
    (hn : 2 ≤ n) (Q : PolygonData d σ) (data : P → PolygonData d σ)
    (hZero : data 0 = Q) (u : ℂ → M) (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] B)
    (f : ℕ → Field) (w : ℕ → ℝ)
    (base : R) (C : P →L[ℝ] R)
    (hSection : ∀ a, ⇑(base + C a) =ᵐ[S.measure]
      fun z ↦ frame z ((data a).residualAlong u z (S.first z)))
    (hJ : ∀ a z, z ∈ openDisc → (data a).complexStructure z = Q.complexStructure z)
    (hK : ∀ j z, z ∈ openDisc → ∀ x v,
      (data (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)).hamiltonianForm z x v =
        Q.hamiltonianForm z x v + w (Nat.pair n j) *
          blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v) :
    ∀ j, ⇑(C (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1)) =ᵐ[S.measure]
      fun z ↦ w (Nat.pair n j) • polygonBlockSeedAction d S Q u frame (f j) z := by
  intro j
  let a : P := lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1
  have hBase : ⇑base =ᵐ[S.measure] fun z ↦ frame z (Q.residualAlong u z (S.first z)) := by
    simpa only [map_zero,add_zero,hZero] using hSection (0 : P)
  filter_upwards [hBase,hSection a,Lp.coeFn_add base (C a),ae_mem_polygonOpenDisc S] with z hB hA hSum hz
  have hAff := polygonBlockSeedResidual_affine (S := S) hn Q (data a) u frame (f j) (w (Nat.pair n j))
    (DiscBoundaryExpansion.openDisc_subset_surface d hz) (hJ a z hz) (hK j z hz)
  rw [hSum,Pi.add_apply,hAff,← hB] at hA
  exact add_left_cancel hA

end JainFirst.Floer.V5.Native

