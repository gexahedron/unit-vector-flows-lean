module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
public import JainFirst.NativeInterface.PolygonEndResidual
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-! The real transverse covector realizes the exact negative Hamiltonian direction in the
native polygon residual, including its actual nonzero cylindrical source basis. -/

open Complex Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer

/-- Real transverse coordinate of an arbitrary complex source frame. -/
def sourceTransverseCovector (a : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (((ContinuousLinearMap.mul ℂ ℂ) a⁻¹).restrictScalars ℝ)

theorem sourceTransverseCovector_apply (a v : ℂ) :
    sourceTransverseCovector a v = (a⁻¹ * v).im := by
  unfold sourceTransverseCovector
  rfl

@[simp] theorem sourceTransverseCovector_longitudinal (a : ℂ) : sourceTransverseCovector a a = 0 := by
  rw [sourceTransverseCovector_apply]
  by_cases ha : a = 0
  · simp [ha]
  · simp [inv_mul_cancel₀ ha]

theorem sourceTransverseCovector_transverse {a : ℂ} (ha : a ≠ 0) :
    sourceTransverseCovector a (Complex.I * a) = 1 := by
  rw [sourceTransverseCovector_apply, show a⁻¹ * (Complex.I * a) = a⁻¹ * a * Complex.I by ring,
    inv_mul_cancel₀ ha,one_mul,Complex.I_im]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}

namespace PolygonData

private theorem hamiltonianForm_mdifferentiableAt (Q : PolygonData d form)
    {z : ℂ} (hz : z ∈ d.surface) (v : ℂ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Q.hamiltonianForm z y v) x := by
  have h := (NativeInterface.V2.hamiltonianForm_smooth Q v).comp (I := I) (s := univ)
    (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun y _ ↦ show (z,y) ∈ d.surface ×ˢ (univ : Set M) from ⟨hz,mem_univ y⟩)
  exact (contMDiffOn_univ.1 h).mdifferentiableAt (by simp)

/-- If the actual variation has transverse source coefficient H, the exact change
of the native Cauchy–Riemann residual is the negative vector field of H. -/
theorem residualAlong_eq_sub_of_transverseHamiltonian (Q Q' : PolygonData d form)
    (u : ℂ → M) {z : ℂ} (hz : z ∈ d.surface) {a : ℂ} (ha : a ≠ 0)
    (H₁ : M → ℝ) (hH : MDifferentiableAt I 𝓘(ℝ) H₁ (u z)) (t : ℝ)
    (hJ : Q'.complexStructure z = Q.complexStructure z)
    (hK : ∀ x v, Q'.hamiltonianForm z x v =
      Q.hamiltonianForm z x v + t * sourceTransverseCovector a v * H₁ x) :
    Q'.residualAlong u z a = Q.residualAlong u z a - t • form.hamiltonianVectorField H₁ (u z) := by
  have hLong : (fun x ↦ Q'.hamiltonianForm z x a) = (fun x ↦ Q.hamiltonianForm z x a) := by
    funext x
    simp only [hK,sourceTransverseCovector_longitudinal,mul_zero,zero_mul,add_zero]
  have hTrans : (fun x ↦ Q'.hamiltonianForm z x (Complex.I * a)) =
      (fun x ↦ Q.hamiltonianForm z x (Complex.I * a)) + t • H₁ := by
    funext x
    simp only [hK,sourceTransverseCovector_transverse ha,mul_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [PolygonData.residualAlong,derivative_eq_mfderiv_sub_hamiltonianForm _ _ hz,hJ,hLong,hTrans]
  rw [form.hamiltonianVectorField_add_smul (Q.hamiltonianForm_mdifferentiableAt hz (Complex.I*a) (u z)) hH]
  abel

/-- The parameter derivative is computed on the existing nonlinear residual, in the
model of its original target tangent fibre. -/
theorem hasDerivAt_residualAlong_of_transverseHamiltonian
    (Q : PolygonData d form) (Q' : ℝ → PolygonData d form)
    (u : ℂ → M) {z : ℂ} (hz : z ∈ d.surface) {a : ℂ} (ha : a ≠ 0)
    (H₁ : M → ℝ) (hH : MDifferentiableAt I 𝓘(ℝ) H₁ (u z)) (t : ℝ)
    (hJ : ∀ r, (Q' r).complexStructure z = Q.complexStructure z)
    (hK : ∀ r x v, (Q' r).hamiltonianForm z x v =
      Q.hamiltonianForm z x v + r * sourceTransverseCovector a v * H₁ x) :
    HasDerivAt (fun r : ℝ ↦ ((Q' r).residualAlong u z a : E))
      (-form.hamiltonianVectorField H₁ (u z) : E) t := by
  let v : E := form.hamiltonianVectorField H₁ (u z)
  let w : E := Q.residualAlong u z a
  have hd : HasDerivAt (fun r : ℝ ↦ w - r • v) (-v) t := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const v).const_sub (F := E) w)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
    residualAlong_eq_sub_of_transverseHamiltonian Q (Q' r) u hz ha H₁ hH r (hJ r) (hK r))

end PolygonData

end JainFirst.Floer

