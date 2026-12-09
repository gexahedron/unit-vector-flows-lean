module

public import JainFirst.NativeInterface.V2.Coherence
public import Mathlib.Data.Set.Defs
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon

/-!
A fixed normalized triangle has zero plumbing parameters. Arbitrary convergent
component rescalings need not become exactly equal to its single chart embedding.
-/

open Filter Function Metric Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open JainFirst.Floer

/-- Frozen original V2 predicate, including exact recovery of the rescaling sequence. -/
def ExactPlumbingCoordinateRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) : Prop :=
  (∀ q b n m C, C ∈ atlas q b n m → q + b = n - 2 ∧
    ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n),
      e.source = {p | SewingPositive p} ∧ (∀ p ∈ e.source, SewingPositive p ∧
        C.parentDomain p = (e p).val) ∧
      ∀ p z, (p, z) ∈ C.region → (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source) ∧
    ∀ n m (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
      (ds : ℕ → Domain (n + 1)) (d : Domain (m + 1))
      (φ : ℕ → Floer.DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)),
      Floer.V4.ComponentLimit X Y ds d φ π →
      (∀ k, ds k ∈ NormalizedDomain (n + 1)) →
      ∃ (q b : ℕ) (C : SewingPatch O q b (n + 1) (m + 1))
        (params : ℕ → SewingParameters q b),
        C ∈ atlas q b (n + 1) (m + 1) ∧
        (∀ k, SewingPositive (params k) ∧ C.parentDomain (params k) = ds k) ∧
        Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
          ∀ᶠ k in atTop, ∀ z ∈ K, (params k, z) ∈ C.region ∧ C.embed (params k) z = (φ k).toFun z

private noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

private noncomputable def rotation (a : ℝ) : DiscAutomorphism where
  toFun z := phase a * z
  invFun z := phase (-a) * z
  inverse := by
    constructor <;> intro z _
    · change phase (-a) * (phase a * z) = z
      rw [← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]
    · change phase a * (phase (-a) * z) = z
      rw [← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
  interior := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, norm_phase, one_mul] using mem_ball_zero_iff.1 hz)
  interior_inv := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, norm_phase, one_mul] using mem_ball_zero_iff.1 hz)
  boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simpa only [norm_mul, norm_phase, one_mul] using mem_sphere_zero_iff_norm.1 hz)
  boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simpa only [norm_mul, norm_phase, one_mul] using mem_sphere_zero_iff_norm.1 hz)
  continuous := (continuous_const.mul continuous_id).continuousOn
  continuous_inv := (continuous_const.mul continuous_id).continuousOn
  holomorphic := by intro z hz; fun_prop
  holomorphic_inv := by intro z hz; fun_prop

private noncomputable def triangle : PolygonDomain 2 where
  angle := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
  angle_nonneg := by
    intro i
    fin_cases i <;> simp <;> positivity
  angle_lt := by
    intro i
    fin_cases i <;> simp <;> linarith [Real.pi_pos]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith [Real.pi_pos]

private theorem triangle_normalized : triangle ∈ NormalizedDomain 2 := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  have h : i = 1 := Fin.ext hi
  subst i
  rfl

private noncomputable def shift (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem tendsto_shift : Tendsto shift atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_rotation (z : ℂ) :
    Tendsto (fun k ↦ (rotation (shift k)).toFun z) atTop (𝓝 z) := by
  have h := ((continuous_phase.tendsto 0).comp tendsto_shift).mul
    (tendsto_const_nhds (x := z))
  simpa only [Function.comp_def, phase_zero, one_mul, rotation] using h

private theorem triangle_componentLimit {O : Type} (o : O) :
    V4.ComponentLimit (fun _ : Fin 3 ↦ o) (fun _ : Fin 3 ↦ o)
      (fun _ : ℕ ↦ triangle) triangle (fun k ↦ rotation (shift k)) id := by
  refine ⟨Function.surjective_id, rfl, ?_, ?_⟩
  · intro i
    have hshift : Tendsto (fun k ↦ -(shift k)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using tendsto_shift.neg
    have h := ((continuous_phase.tendsto 0).comp hshift).mul
      (tendsto_const_nhds (x := triangle.puncture i))
    simpa only [Function.comp_def, phase_zero, one_mul, id_eq, rotation] using h
  · intro i z hz
    obtain ⟨a, ha, rfl⟩ := hz
    have ha' : Tendsto (fun k ↦ a + shift k) atTop (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add tendsto_shift
    filter_upwards [ha'.eventually (isOpen_Ioo.mem_nhds ha)] with k hk
    refine ⟨i, ⟨a + shift k, hk, ?_⟩, rfl⟩
    change phase (a + shift k) = phase (shift k) * phase a
    rw [phase_add, mul_comm]

private noncomputable def point : ℂ := ((1 / 2 : ℝ) : ℂ)

private theorem norm_point : ‖point‖ = (1 / 2 : ℝ) := by
  norm_num [point, Complex.norm_real, Real.norm_eq_abs]

private theorem point_mem_surface : point ∈ triangle.surface := by
  refine ⟨mem_closedBall_zero_iff.2 (by rw [norm_point]; norm_num), ?_⟩
  rintro ⟨i, hi⟩
  have h := mem_sphere_zero_iff_norm.mp (triangle.puncture_mem_discBoundary i)
  rw [hi, norm_point] at h
  norm_num at h

private theorem rotation_moves_point (k : ℕ) :
    (rotation (shift k)).toFun point ≠ point := by
  have hpos : 0 < shift k := by unfold shift; positivity
  have hle : shift k ≤ (1 : ℝ) := by
    unfold shift
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos
    (hle.trans_lt (by linarith [Real.pi_gt_three]))
  intro h
  have him := congrArg Complex.im h
  change (phase (shift k) * point).im = point.im at him
  rw [Complex.mul_im, show point.im = 0 from Complex.ofReal_im _,
    show point.re = (1 / 2 : ℝ) from Complex.ofReal_re _,
    phase, Complex.exp_ofReal_mul_I_im] at him
  nlinarith

/-- Exact eventual recovery of arbitrary rescalings is impossible on the normalized
three-punctured disc. Its chart has zero parameters, but the rescalings can vary. -/
theorem not_exactPlumbingCoordinateRealization {O : Type} [Nonempty O]
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) :
    ¬ ExactPlumbingCoordinateRealization atlas := by
  intro h
  let o : O := Classical.choice inferInstance
  obtain ⟨q, b, C, params, hC, _, _, hcover⟩ :=
    h.2 1 1 (fun _ : Fin 3 ↦ o) (fun _ : Fin 3 ↦ o) (fun _ ↦ triangle) triangle
      (fun k ↦ rotation (shift k)) id (triangle_componentLimit o)
      (fun _ ↦ triangle_normalized)
  have hdim : q + b = 0 := (h.1 q b 2 2 C hC).1
  have hq : q = 0 := by omega
  have hb : b = 0 := by omega
  subst q
  subst b
  have heq : ∀ᶠ k : ℕ in atTop,
      C.embed (params 0) point = (rotation (shift k)).toFun point := by
    filter_upwards [hcover {point} isCompact_singleton
      (singleton_subset_iff.mpr point_mem_surface)] with k hk
    have hparam : params k = params 0 := Subsingleton.elim _ _
    rw [← hparam]
    exact (hk point (mem_singleton _)).2
  have hconstant : Tendsto (fun k ↦ (rotation (shift k)).toFun point) atTop
      (𝓝 (C.embed (params 0) point)) := tendsto_const_nhds.congr' heq
  have hpoint : C.embed (params 0) point = point :=
    tendsto_nhds_unique hconstant (tendsto_rotation point)
  obtain ⟨k, hk⟩ := heq.exists
  exact rotation_moves_point k (hk.symm.trans hpoint)

end JainFirst.NativeInterface.V2
