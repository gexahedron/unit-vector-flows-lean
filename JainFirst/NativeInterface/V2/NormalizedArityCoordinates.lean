module

public import JainFirst.NativeInterface.V2.NormalizedDomainChart
public import JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Use the actual normalized domain homeomorphism directly at an arity
known to be stable, together with the full positive sewing source.
-/

open Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- The existing normalized chart indexed by the full input arity. -/
def normalizedDomainArityHomeomorph (n : ℕ) (hn : 2 ≤ n) :
    (Fin (n - 2) → ℝ) ≃ₜ NormalizedDomain n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k => exact normalizedDomainHomeomorph k

theorem normalizedDomainArityHomeomorph_angle_contDiff (n : ℕ) (hn : 2 ≤ n) :
    ContDiff ℝ ∞ (fun x ↦ ((normalizedDomainArityHomeomorph n hn) x).val.angle) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k => exact contDiff_normalizedDomain_angle k

theorem normalizedDomainArityHomeomorph_symm_contDiffOn_of_angles
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 2 ≤ n)
    {D : E → NormalizedDomain n} {S : Set E}
    (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).val.angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ (normalizedDomainArityHomeomorph n hn).symm (D x)) S := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k => exact contDiffOn_normalizedCoordinates_of_angles hD

/-- The full positive source is open for every sewing parameter dimension. -/
theorem isOpen_sewingPositive {q b : ℕ} : IsOpen {p : SewingParameters q b | SewingPositive p} := by
  have h : {p : SewingParameters q b | SewingPositive p} =
      ⋂ e : Fin q, {p : SewingParameters q b | 0 < p.1 e} := by
    ext p
    simp only [SewingPositive, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const ((continuous_apply e).comp continuous_fst)

/-- Every nonnegative sewing tuple is approached by positive tuples with
the same body variables. -/
theorem sewingNonnegative_mem_closure_positive {q b : ℕ} (p : SewingParameters q b)
    (hp : ∀ e, 0 ≤ p.1 e) : p ∈ closure {r | SewingPositive r} := by
  let f (t : ℝ) : SewingParameters q b := (fun e ↦ p.1 e + t, p.2)
  have hC : Continuous f :=
    (continuous_pi fun _ ↦ continuous_const.add continuous_id).prodMk continuous_const
  have hMap : MapsTo f (Ioi (0 : ℝ)) {r | SewingPositive r} :=
    fun _ ht e ↦ add_pos_of_nonneg_of_pos (hp e) ht
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have h := hMap.closure hC h0
  have hEq : f 0 = p := Prod.ext (funext fun e ↦ add_zero (p.1 e)) rfl
  rwa [hEq] at h

end JainFirst.NativeInterface.V2
