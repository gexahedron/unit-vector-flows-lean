module

public import JainFirst.PaperFaithful.CO2.QuantumSocle
public import JainFirst.EquatorJacobianCompletion
public import JainFirst.FiniteJetIdealCertificate
public import JainFirst.TopProductJet
public import JainFirst.IteratedDualGradient
import all JainFirst.PaperFaithful.CO2.QuantumSocle
import all JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.CliffordQuantumJacobian

/-! # The finite jet of the source closed–open map on the critical torus -/

@[expose] public noncomputable section
namespace JainFirst.PaperFaithful
open MvPolynomial IteratedDualNumbers JainFirst.Floer JainFirst.CliffordClosedOpen
open scoped BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClosedOpenJet
variable (k : Type) [Field k] (n : ℕ)

abbrev variableIdeal := Ideal.span (Set.range (generator k n))

theorem variables_pow : variableIdeal k n ^ (n + 1) = ⊥ := by
  simpa only [Fintype.card_fin] using EquatorJacobian.span_range_pow_succ_eq_bot
    (generator k n) (fun i => by rw [pow_two, generator_mul_self])

/-- Squaring kills the full augmentation ideal in characteristic two. -/
private theorem square_zero [CharP k 2] {z : Tower k n} (hz : z ∈ variableIdeal k n) : z^2 = 0 := by
  let : Nontrivial (Tower k n) := ⟨socle k n, 0, socle_ne_zero k n⟩
  let : CharP (Tower k n) 2 := charP_of_injective_algebraMap (algebraMap k (Tower k n)).injective 2
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; rw [pow_two, generator_mul_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_pow_char, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, mul_pow, hx, mul_zero]

end ClosedOpenJet

open ClosedOpenJet
variable {k ι H : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module k H]
    (q : ι → k) (roots : ι → kˣ) (F : (Finset ι →₀ k) →ₗ[k] H)

local notation "n" => Fintype.card ι
local notation "index" => (Fintype.equivFin ι).symm
local notation "B₀" => Tower k n
local notation "J" => variableIdeal k n
local notation "co" => F ∘ₗ (CO2.quantumPresentation q).toLinearMap

/-- Raw insertion for the counted source map over the squarefree tower. The
unit-slot term of a square primitive contributes `P * b i`. The rank identity
is obtained on the separate one-variable quadratic probes. Evaluation descends
to cohomology after both the scalar curvature and its partials vanish. -/
def SourceClosedOpenJet : Prop :=
  ∃ (y g : Fin n → B₀) (P : B₀) (b : Fin n → B₀)
    (A : Matrix (Fin n) (Fin n) B₀) (C₂ : Matrix (Fin n) (Fin n) k),
    constant k n P = 0 ∧ (∀ i, g i = coefficientPartial k n i P) ∧
    (fun i => y i ^ 2) = A.mulVec g + (fun i => P * b i) ∧
    A.map (constantHom k n) * C₂ = Matrix.diagonal (fun i => (roots (index i) : k)^2) ∧
    (∀ i, y i - algebraMap k B₀ (roots (index i) : k) * generator k n i ∈ J ^ 2) ∧
    (P = 0 → (∀ i, g i = 0) →
      ∃ (ev : H →+ B₀),
        ev (co 1) = 1 ∧ (∀ a b, ev (co (a*b)) = ev (co a) * ev (co b)) ∧
        ∀ i, ev (co (pointClass q (index i) - algebraMap k _ (roots (index i) : k))) = y i)

/-- The protected diagonal jet gives injectivity on the actual squarefree incidence basis. -/
theorem sourceClosedOpenJet_injective (hr : ∀ i, (roots i : k)^2 = q i)
    (h : SourceClosedOpenJet q roots F) : Function.Injective F := by
  classical
  obtain ⟨y,g,P,b,A,C₂,hP,partials,squares,quadratics,jet,evaluation⟩ := h
  let lin (i : Fin n) : B₀ := algebraMap k _ (roots (index i) : k) * generator k n i
  have hl i : lin i ∈ J := (J).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  have hy i : y i ∈ J := by
    have low := Ideal.pow_le_self (I := J) (by decide : 2 ≠ 0) (jet i)
    exact (sub_add_cancel _ _ : y i - lin i + lin i = _ ) ▸ (J).add_mem low (hl i)
  have hD : (Matrix.diagonal (fun i : Fin n => (roots (index i) : k)^2)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (roots _).ne_zero
  have yz : (fun i => y i ^ 2) = 0 := funext fun i => square_zero k n (hy i)
  have multiples := FiniteJetIdealCertificate.coefficients_are_potential_multiples
    (constantHom k n) (unit_of_constant n) A C₂ _ g b P (yz.symm.trans squares) quadratics hD
  have flat := eq_zero_of_partials_mul k n P hP fun i => (partials i) ▸ multiples i
  have dg i : g i = 0 := by
    obtain ⟨v,hv⟩ := multiples i
    rw [hv, flat, zero_mul]
  obtain ⟨ev,h1,hm,he⟩ := evaluation flat dg
  let f : SphereQuantumPresentation q →+* B₀ :=
    { ev.comp (co).toAddMonoidHom with map_one' := h1, map_mul' := hm }
  have top : f (CO2.quantumSocle q (fun i => (roots i : k))) ≠ 0 := by
    rw [CO2.quantumSocle, map_prod, ← (index).prod_comp]
    change (∏ i : Fin n, ev (co (pointClass q (index i) - algebraMap k _ (roots (index i) : k)))) ≠ 0
    simp only [he]
    rw [TopProductJet.prod_eq_of_nilpotent J n (variables_pow k n) _ lin hy hl jet]
    simp only [lin, Finset.prod_mul_distrib, prod_generator_eq_socle, ← map_prod]
    have hu : IsUnit (algebraMap k B₀ (∏ i : Fin n, (roots (index i) : k))) :=
      (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (roots (index i)).ne_zero))).map _
    exact fun hz => socle_ne_zero k n (hu.mul_left_cancel (hz.trans (mul_zero _).symm))
  have inj := (CO2.quantum_injective_iff_socle q _ hr f.toAddMonoidHom
    (fun a b ha => by change f (a*b) = 0; rw [map_mul, show f a = 0 from ha, zero_mul])).2 top
  intro a b hab
  obtain ⟨x,rfl⟩ := (CO2.quantumPresentation q).surjective a
  obtain ⟨z,rfl⟩ := (CO2.quantumPresentation q).surjective b
  exact congrArg (CO2.quantumPresentation q) (inj (congrArg ev hab))

end JainFirst.PaperFaithful
