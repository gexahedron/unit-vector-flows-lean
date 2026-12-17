module

public import JainFirst.Pairwise.SphereEndShearStationary
public import TauCeti.Geometry.Manifold.Flow.Complete

/-! Complete native Hamiltonian flows on the compact sphere product. -/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- The native Hamiltonian field for the sum of the two sphere area forms. -/
def edgeHamiltonianField (H : N → ℝ) (p : N) : TangentSpace I₂ p :=
  (σedge).hamiltonianVectorField H p

theorem contMDiff_edgeHamiltonianField {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) :
    ContMDiff I₂ (I₂).tangent ∞ (fun p ↦
      (⟨p, edgeHamiltonianField H p⟩ : TangentBundle I₂ N)) := by
  have hσ := (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  exact hσ.contMDiff_hamiltonianVectorField (n := ∞) (by simp) (by simpa using hH)

theorem isComplete_edgeHamiltonianField {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) :
    IsCompleteVectorField (edgeHamiltonianField H) :=
  isCompleteVectorField_of_compactSpace ((contMDiff_edgeHamiltonianField hH).of_le (by simp))

/-- The actual maximal flow, which is complete for smooth Hamiltonians on this product. -/
def edgeHamiltonianFlow (H : N → ℝ) (t : ℝ) (p : N) : N :=
  flowOf (edgeHamiltonianField H) t p

theorem contMDiff_edgeHamiltonianFlow {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) :
    ContMDiff (𝓘(ℝ).prod I₂) I₂ ∞ (fun q : ℝ × N ↦ edgeHamiltonianFlow H q.1 q.2) := by
  have hf := contMDiffOn_flowOf (n := ⊤) (by simp) (contMDiff_edgeHamiltonianField hH)
  rw [(isComplete_edgeHamiltonianField hH).flowDomain_eq_univ, contMDiffOn_univ] at hf
  exact hf

@[simp] theorem edgeHamiltonianFlow_zero (H : N → ℝ) (p : N) : edgeHamiltonianFlow H 0 p = p :=
  flowOf_zero _ p

theorem edgeHamiltonianFlow_neg_flow {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (t : ℝ) (p : N) :
    edgeHamiltonianFlow H (-t) (edgeHamiltonianFlow H t p) = p :=
  flowOf_neg_flowOf ((contMDiff_edgeHamiltonianField hH).of_le (by simp))
    ((isComplete_edgeHamiltonianField hH).mem_flowDomain t p)

theorem edgeHamiltonianFlow_flow_neg {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (t : ℝ) (p : N) :
    edgeHamiltonianFlow H t (edgeHamiltonianFlow H (-t) p) = p :=
  flowOf_flowOf_neg ((contMDiff_edgeHamiltonianField hH).of_le (by simp))
    (isComplete_edgeHamiltonianField hH) t p

/-- Each fixed-time map is a smooth diffeomorphism with inverse the negative-time map. -/
def edgeHamiltonianTimeDiffeomorph (H : N → ℝ) (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (t : ℝ) :
    N ≃ₘ^∞⟮I₂, I₂⟯ N where
  toEquiv := ⟨edgeHamiltonianFlow H t, edgeHamiltonianFlow H (-t),
    edgeHamiltonianFlow_neg_flow hH t, edgeHamiltonianFlow_flow_neg hH t⟩
  contMDiff_toFun := (contMDiff_edgeHamiltonianFlow hH).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_edgeHamiltonianFlow hH).comp (contMDiff_const.prodMk contMDiff_id)

theorem isMIntegralCurve_edgeHamiltonianFlow {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (p : N) :
    IsMIntegralCurve (fun t ↦ edgeHamiltonianFlow H t p) (edgeHamiltonianField H) := by
  have h := isMIntegralCurveOn_flowOf ((contMDiff_edgeHamiltonianField hH).of_le (by simp)) p
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  simpa only [edgeHamiltonianFlow, (isComplete_edgeHamiltonianField hH).flowDomain_eq_univ,
    mem_univ, ofPred_true] using h

/-- The global flow agrees with any explicit integral curve on an open interval
containing its initial time. -/
theorem edgeHamiltonianFlow_eq_of_isMIntegralCurveOn {H : N → ℝ}
    (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) {γ : ℝ → N} {a b t : ℝ}
    (hγ : IsMIntegralCurveOn γ (edgeHamiltonianField H) (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    edgeHamiltonianFlow H t (γ 0) = γ t := by
  rw [edgeHamiltonianFlow, flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve ((contMDiff_edgeHamiltonianField hH).of_le (by simp)) h0 rfl ht

theorem edgeHamiltonianFlow_eq_self {H : N → ℝ} (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) {p : N}
    (hp : edgeHamiltonianField H p = 0) (t : ℝ) : edgeHamiltonianFlow H t p = p :=
  flowOf_eq_of_isMIntegralCurve ((contMDiff_edgeHamiltonianField hH).of_le (by simp))
    (isMIntegralCurve_const hp) t

/-- The native cutoff shear flow. -/
def nativeSphereEndShearFlow (a ε t : ℝ) : N → N :=
  edgeHamiltonianFlow (nativeSphereEndShearHamiltonian a ε) t

/-- The native opposite-rotation flow. -/
def nativeSphereEndRotationFlow {R : ℝ} (D : SphereEndShearData R) (t : ℝ) : N → N :=
  edgeHamiltonianFlow (nativeSphereEndRotationHamiltonian D) t

theorem nativeSphereEndShearFlow_antidiagonal {a : ℝ} (ha : 1 < a) (ε t : ℝ)
    (h : heightDomain) (θ : ℝ) :
    nativeSphereEndShearFlow a ε t (edgeAngleMap (sphereEndAntidiagonalChart h θ)) =
      edgeAngleMap (sphereEndAntidiagonalChart h θ) :=
  edgeHamiltonianFlow_eq_self (contMDiff_nativeSphereEndShearHamiltonian ha ε)
    (nativeSphereEndShearHamiltonian_antidiagonal ha ε h θ) t

theorem nativeSphereEndShearFlow_polar {a : ℝ} (ha : 1 < a) (ε t : ℝ) {p : N}
    (hp : 3 / 4 < |edgeSphereCoordinate 2 p.1|) : nativeSphereEndShearFlow a ε t p = p :=
  edgeHamiltonianFlow_eq_self (contMDiff_nativeSphereEndShearHamiltonian ha ε)
    (nativeSphereEndShearHamiltonian_polar a ε hp) t

end JainFirst.Pairwise.GraphTrace
