module

public import JainFirst.StripBubble4Terminal
import all JainFirst.StripBubble2Footprints

/-!
# The mixed `J₀` boundary stopping bound

Both discs and spheres frozen at a triangle boundary use the actual product
structure. A sphere consumes two units of `2π` and a disc one unit. Actual
removed-mass limits give the native residual budget and a finite terminal chain.
Terminality is relative to this geometric mass-removal relation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- Actual nonconstant `J₀` spheres and labelled triangle discs. -/
@[expose]
def TriangleBoundaryBubble :=
  {s : HolomorphicSphere triangleProductStructure // ∃ x y, s.val x ≠ s.val y} ⊕
    (Σ _b : Fin 2, {d : HolomorphicDisc triangleModel triangle triangleProductStructure //
      d.val.Nonconstant})

/-- The actual symplectic area of a boundary bubble. -/
@[expose]
def TriangleBoundaryBubble.energy (b : TriangleBoundaryBubble) : ℝ :=
  match b with
  | .inl s => s.val.area trineProductForm
  | .inr d => d.2.val.val.area trineProductForm

/-- A sphere costs two `2π` units and a disc one unit. -/
@[expose]
def TriangleBoundaryBubble.weight (b : TriangleBoundaryBubble) : ℕ :=
  match b with
  | .inl _ => 2
  | .inr _ => 1

/-- The checked area thresholds give the weighted energy gap for actual bubbles. -/
theorem TriangleBoundaryBubble.two_pi_mul_weight_le_energy (b : TriangleBoundaryBubble) :
    (2 * Real.pi) * b.weight ≤ b.energy := by
  cases b with
  | inl s =>
    change (2 * Real.pi) * (2 : ℝ) ≤ s.val.area trineProductForm
    linarith [triangleProduct_four_pi_le_sphere_area s.val s.property]
  | inr d =>
    simpa only [TriangleBoundaryBubble.weight, Nat.cast_one, mul_one,
      TriangleBoundaryBubble.energy] using
      triangleProduct_two_pi_le_disc_area d.2.val d.2.property

private theorem triangle_bubble_energy_gap (b : TriangleBoundaryBubble) :
    2 * Real.pi ≤ b.energy := by
  have hw : 1 ≤ b.weight := by cases b <;> simp [TriangleBoundaryBubble.weight]
  have hwR : (1 : ℝ) ≤ b.weight := by exact_mod_cast hw
  nlinarith [b.two_pi_mul_weight_le_energy, Real.pi_pos]

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}

/-- Nested native remaining regions whose removed mass is the actual bubble area. -/
@[expose]
def TriangleBoundaryFootprintStep (u : ℕ → Strip D input output)
    (S : ℕ → Set ℂ) (b : TriangleBoundaryBubble) (T : ℕ → Set ℂ) : Prop :=
  (∀ n, MeasurableSet (T n)) ∧ (∀ n, T n ⊆ S n) ∧
    Tendsto (fun n ↦ ∫ z in S n \ T n, (u n).complexDensity z) atTop (𝓝 b.energy)

/-- Native mass removal is well founded. Every geometric extraction relation
contained in these mass-removal steps inherits this stopping property. -/
theorem wellFounded_triangle_boundary_footprints
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    WellFounded (fun T S : ℕ → Set ℂ ↦ ∃ b, TriangleBoundaryFootprintStep u S b T) :=
  StripCompactness.wellFounded_extraction_of_energy_gap
    (R := TriangleBoundaryFootprintStep u) (by positivity : 0 < 2 * Real.pi)
    (StripCompactness.residualEnergy_nonneg u hA) triangle_bubble_energy_gap
    (fun _ _ _ hs ↦ StripCompactness.residualEnergy_step u hA hs.1 hs.2.1 hs.2.2)

private theorem triangle_weight_sum_le (bs : List TriangleBoundaryBubble) :
    (2 * Real.pi) * ((bs.map TriangleBoundaryBubble.weight).sum : ℝ) ≤
      (bs.map TriangleBoundaryBubble.energy).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    nlinarith [b.two_pi_mul_weight_le_energy]

/-- Mixed boundary extraction terminates with the actual residual-plus-area
budget. Its weighted bound charges every `J₀` sphere twice and every disc once;
no stepwise energy inequality is an additional hypothesis. -/
theorem exists_terminal_triangle_boundary_footprints
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (S : ℕ → Set ℂ) :
    ∃ (bs : List TriangleBoundaryBubble) (T : ℕ → Set ℂ),
      StripCompactness.ExtractionChain (TriangleBoundaryFootprintStep u) S bs T ∧
      (∀ b U, ¬ TriangleBoundaryFootprintStep u T b U) ∧
      0 ≤ StripCompactness.residualEnergy u T ∧
      StripCompactness.residualEnergy u T + (bs.map TriangleBoundaryBubble.energy).sum ≤
        StripCompactness.residualEnergy u S ∧
      bs.length ≤ ⌊StripCompactness.residualEnergy u S / (2 * Real.pi)⌋₊ ∧
      (bs.map TriangleBoundaryBubble.weight).sum ≤
        ⌊StripCompactness.residualEnergy u S / (2 * Real.pi)⌋₊ ∧
      (bs.map TriangleBoundaryBubble.weight).sum ≤ ⌊A / (2 * Real.pi)⌋₊ := by
  obtain ⟨bs, T, hc, ht, hb, hn⟩ := StripCompactness.exists_terminal_extraction_of_energy_gap
    (R := TriangleBoundaryFootprintStep u)
    (by positivity : 0 < 2 * Real.pi) (StripCompactness.residualEnergy_nonneg u hA)
    triangle_bubble_energy_gap
    (fun _ _ _ hs ↦ StripCompactness.residualEnergy_step u hA hs.1 hs.2.1 hs.2.2) S
  have hnonneg := StripCompactness.residualEnergy_nonneg u hA T
  have hw : (bs.map TriangleBoundaryBubble.weight).sum ≤
      ⌊StripCompactness.residualEnergy u S / (2 * Real.pi)⌋₊ := by
    apply (Nat.le_floor_iff (div_nonneg
      (StripCompactness.residualEnergy_nonneg u hA S) (by positivity))).2
    rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm]
    have hweight := triangle_weight_sum_le bs
    linarith
  exact ⟨bs, T, hc, ht, hnonneg, hb, hn, hw,
    hw.trans (Nat.floor_mono (div_le_div_of_nonneg_right
      (StripCompactness.residualEnergy_le u hA S) (by positivity)))⟩

end JainFirst.Floer
