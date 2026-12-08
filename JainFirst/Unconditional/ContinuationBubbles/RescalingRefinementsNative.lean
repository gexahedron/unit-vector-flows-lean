module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingRefinements
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore

/-! Stability of the literal original rescaling, not merely of a
sequence attached after the fact. An ordered level has its exact
same shift at each retained original index. Its persistent native mass
and all existing chart limits refine simultaneously. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- The true original affine source: add the ordered shift once, and
keep the outgoing upper half-plane rotation when that is the branch. -/
def originalSelectedBubbleAffine (edge : Option Bool) (a : ℝ) (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) + match edge with
  | none => StableExtraction.planeRescale c ε z
  | some top => boundaryAffine top c.re ε z

theorem originalSelectedBubbleAffine_plane (a : ℝ) (c : ℂ) (ε : ℝ) (z : ℂ) :
    originalSelectedBubbleAffine none a c ε z =
      StableExtraction.planeRescale ((a : ℂ) + c) ε z := by
  simp only [originalSelectedBubbleAffine,StableExtraction.planeRescale,add_assoc]

theorem originalSelectedBubbleAffine_boundary (top : Bool) (a : ℝ) (c : ℂ) (ε : ℝ) (z : ℂ) :
    originalSelectedBubbleAffine (some top) a c ε z =
      boundaryAffine top (a+c.re) ε z := by
  cases top <;>
    simp [originalSelectedBubbleAffine,boundaryAffine,Complex.ofReal_add,sub_eq_add_neg,add_assoc]

/-- Original shifted chart graph commutes exactly with the original-index
refinement. This is definitional for the original strip and shift. -/
theorem selectedWindowGaugedComplexGraph_refinement
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (ρ : ℕ → ℕ) :
    selectedWindowGaugedComplexGraph G u (σ ∘ ρ) (a ∘ ρ) =
      selectedWindowGaugedComplexGraph G u σ a ∘ ρ :=
  rfl

/-- An evaluated rescaling always uses the corresponding original
physical strip in its actual affine footprint. -/
theorem selectedWindowGaugedComplexGraph_original_affine
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ)
    (edge : Option Bool) (c : ℂ) (ε : ℝ) (z : ℂ) :
    let A := match edge with
      | none => StableExtraction.planeRescale c ε
      | some top => boundaryAffine top c.re ε
    G (selectedWindowGaugedComplexGraph G u σ a n (A z)) =
      (L (A z),stripMap (u (σ n)).map (L (originalSelectedBubbleAffine edge (a n) c ε z))) := by
  dsimp only
  rw [selectedWindowGaugedComplexGraph_recover]
  have hL (v : ℂ) : L ((a n : ℂ) + v) = L v + (a n,0) := by
    rw [map_add,add_comm]
    rfl
  cases edge <;> simp only [originalSelectedBubbleAffine,hL]

/-- A normalized rescaling of a particular originally selected
concentration point. Every witness uses the one named actual gauge and
the selected indices and ordered shifts. The two supplied graph labels
are retained literally, including the finite value of the signed gap. -/
structure NativeSelectedGraphRescaling
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (δ : ℝ) (K : Set M) (Z : Finset R2)
    (v : R2 → M) (q : R2) (e : R2 × M → Y) (J : SmoothAlmostComplexStructure IG (R2 × M))
    (KG label₀ label₁ : Set (R2 × M)) (c : ℕ → ℂ) (ε R : ℕ → ℝ) : Prop where
  selected : NativeSelectedBubbleWindows u σ a δ K Z v
  root_in_punctures : q ∈ Z
  scales : GraphHoferScales e (selectedWindowGaugedComplexGraph G u σ a) (LInv q) c ε R
  branch : RescaledGraphBranch e J KG label₀ label₁ (LInv q)
    (selectedWindowGaugedComplexGraph G u σ a) c ε

variable {u : ℕ → ContinuationStrip D lower upper input output}
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2}
  {v : R2 → M} {q : R2} {e : R2 × M → Y}
  {KG label₀ label₁ : Set (R2 × M)}
  {c : ℕ → ℂ} {ε R : ℕ → ℝ}

/-- The rescaling gives the original, unscaled positive mass lower bound
in every radius at the same physical attachment point. -/
theorem NativeSelectedGraphRescaling.persistent_original_mass
    {G : Gauge} {J : SmoothAlmostComplexStructure IG (R2 × M)}
    (h : NativeSelectedGraphRescaling G u σ a δ K Z v q e J KG label₀ label₁ c ε R)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, δ ≤ ∫ x in ball (q + (a n,0)) r ∩ openStrip,
      continuationDensity D (u (σ n)).map x := by
  filter_upwards [h.selected.persistent_mass q h.root_in_punctures r hr] with n hn
  exact (selectedBubbleWindowMass_eq_physical_ball u σ a n q r) ▸ hn

/-- The original mass bound, ordered indices, both physical labels,
normalization and every branch jet survive one common strict refinement.
No value, label, attachment or scale is recomputed. -/
theorem NativeSelectedGraphRescaling.refine
    {G : Gauge} {J : SmoothAlmostComplexStructure IG (R2 × M)}
    (h : NativeSelectedGraphRescaling G u σ a δ K Z v q e J KG label₀ label₁ c ε R)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NativeSelectedGraphRescaling G u (σ ∘ ρ) (a ∘ ρ) δ K Z v q e J KG label₀ label₁
      (c ∘ ρ) (ε ∘ ρ) (R ∘ ρ) :=
  ⟨h.selected.refine hρ,h.root_in_punctures,h.scales.refine hρ,h.branch.refine hρ⟩

/-- Convenience packaging for the exact indices selected while normalizing
and then dispatched through the plane/lower/upper alternatives. Neither
refinement can be replaced by an unrelated subsequence. -/
theorem NativeSelectedGraphRescaling.of_double_selection
    {G : Gauge} {J : SmoothAlmostComplexStructure IG (R2 × M)}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) (hq : q ∈ Z)
    {τ κ : ℕ → ℕ} (hτ : StrictMono τ) (hκ : StrictMono κ)
    (hScale : GraphHoferScales e (selectedWindowGaugedComplexGraph G u σ a ∘ τ ∘ κ)
      (LInv q) c ε R)
    (hCase : RescaledGraphBranch e J KG label₀ label₁ (LInv q)
      (selectedWindowGaugedComplexGraph G u σ a ∘ τ ∘ κ) c ε) :
    NativeSelectedGraphRescaling G u (σ ∘ τ ∘ κ) (a ∘ τ ∘ κ) δ K Z v q e J KG label₀ label₁
      c ε R :=
  ⟨h.refine (hτ.comp hκ),hq,hScale,hCase⟩

/-- A directly usable finite-root certificate, retaining the exact
selected sequence and shift needed by the common root diagonal. -/
def HasNativeSelectedGraphRescaling
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (δ : ℝ) (K : Set M) (Z : Finset R2)
    (v : R2 → M) (q : R2) (e : R2 × M → Y) (J : SmoothAlmostComplexStructure IG (R2 × M))
    (KG label₀ label₁ : Set (R2 × M)) : Prop :=
  ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
    NativeSelectedGraphRescaling G u σ a δ K Z v q e J KG label₀ label₁ c ε R

theorem HasNativeSelectedGraphRescaling.refine
    {G : Gauge} {J : SmoothAlmostComplexStructure IG (R2 × M)}
    (h : HasNativeSelectedGraphRescaling G u σ a δ K Z v q e J KG label₀ label₁)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    HasNativeSelectedGraphRescaling G u (σ ∘ ρ) (a ∘ ρ) δ K Z v q e J KG label₀ label₁ := by
  obtain ⟨c,ε,R,h⟩ := h
  exact ⟨c ∘ ρ,ε ∘ ρ,R ∘ ρ,h.refine hρ⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.originalSelectedBubbleAffine_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.originalSelectedBubbleAffine_boundary

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_original_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedWindowGaugedComplexGraph_original_affine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.persistent_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.persistent_original_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.of_double_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedGraphRescaling.of_double_selection

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.HasNativeSelectedGraphRescaling.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.HasNativeSelectedGraphRescaling.refine
