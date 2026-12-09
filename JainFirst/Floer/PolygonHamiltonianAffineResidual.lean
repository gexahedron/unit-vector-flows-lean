module

public import JainFirst.Floer.PolygonHamiltonianDirection
import all JainFirst.Floer.PolygonHamiltonianDirection

/-! The physical residual is affine in a Hamiltonian one-form with the
almost complex structure fixed. Both actual source slots are retained. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.PolygonData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

theorem residualAlong_eq_add_of_hamiltonianSlots (Q Q' : PolygonData d form)
    (u : ℂ → M) {z : ℂ} (hz : z ∈ d.surface) (a : ℂ)
    (hJ : Q'.complexStructure z = Q.complexStructure z)
    (K : ℂ → M → ℝ)
    (hK : ∀ v y, Q'.hamiltonianForm z y v = Q.hamiltonianForm z y v + K v y) :
    let X (v : ℂ) := form.hamiltonianVectorField (K v) (u z)
    Q'.residualAlong u z a = Q.residualAlong u z a +
      (Q.complexStructure z).toEndomorphism (u z) (X a) - X (Complex.I * a) := by
  let X (v : ℂ) := form.hamiltonianVectorField (K v) (u z)
  let V (v : ℂ) := form.hamiltonianVectorField (fun y ↦ Q.hamiltonianForm z y v) (u z)
  let Jz := (Q.complexStructure z).toEndomorphism (u z)
  have hV (v : ℂ) :
      form.hamiltonianVectorField (fun y ↦ Q'.hamiltonianForm z y v) (u z) = V v + X v := by
    have hK' : K v = fun y ↦ Q'.hamiltonianForm z y v - Q.hamiltonianForm z y v := by
      funext y
      rw [hK]
      abel
    have hd : MDifferentiableAt I 𝓘(ℝ) (K v) (u z) := by
      rw [hK']
      exact (Q'.hamiltonianForm_mdifferentiableAt hz v (u z)).sub
        (Q.hamiltonianForm_mdifferentiableAt hz v (u z))
    rw [show (fun y ↦ Q'.hamiltonianForm z y v) = (fun y ↦ Q.hamiltonianForm z y v) + K v from
      funext (hK v)]
    exact form.hamiltonianVectorField_add (Q.hamiltonianForm_mdifferentiableAt hz v (u z)) hd
  simp only [PolygonData.residualAlong, PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm _ _ hz,hJ,hV]
  let du := mfderiv 𝓘(ℝ,ℂ) I u z
  change du (Complex.I * a) - (V (Complex.I*a) + X (Complex.I*a)) - Jz (du a - (V a + X a)) =
    du (Complex.I*a) - V (Complex.I*a) - Jz (du a - V a) + Jz (X a) - X (Complex.I*a)
  rw [map_sub,map_add,map_sub]
  abel

end JainFirst.Floer.PolygonData
