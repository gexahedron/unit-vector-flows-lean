module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingGeometry

/-! Compose an exact finite family of already extracted compact root charts
into the native physical affine packing. Every root keeps its own literal
original coefficient comparison, physical curve and original-source limit
of the mass on every compact test. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationCentralEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Domain of the original selected affine branch. -/
def compactRootDomain (edge : Option Bool) : Set ℂ :=
  match edge with
  | none => univ
  | some _ => boundaryHalfPlane

/-- The actual physical curve, its exact affine data and the convergence
of the original density on compact tests. The field for original mass is
not derivable from area positivity alone: the native chart adapter
supplies it using the actual local strip equation and source measure. -/
structure CompactChargedPhysicalRootChart
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (p : R2) where
  edge : Option Bool
  center : ℕ → ℂ
  radius : ℕ → ℝ
  physicalMap : ℂ → X
  correct_edge : ∀ top, edge = some top → p.2 = if top then 1 else 0
  center_tendsto : Tendsto center atTop (𝓝 (LInv p))
  radius_pos : ∀ n, 0 < radius n
  radius_tendsto : Tendsto radius atTop (𝓝 0)
  area_integrable : IntegrableOn (boundaryAreaDensity Ω physicalMap (compactRootDomain edge))
    (compactRootDomain edge)
  area_pos : 0 < ∫ z in compactRootDomain edge, boundaryAreaDensity Ω physicalMap (compactRootDomain edge) z
  physical_mass : ∀ {A : Set ℂ}, IsCompact A → A ⊆ compactRootDomain edge →
    (∀ᶠ n in atTop, physicalBubbleFootprint
      (compactRootPhysicalCenter edge (a n) (center n)) (compactRootSignedScale edge (radius n)) A ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint
      (compactRootPhysicalCenter edge (a n) (center n)) (compactRootSignedScale edge (radius n)) A,
      continuationDensity D (u (σ n)).map q) atTop
      (𝓝 (∫ z in A, boundaryAreaDensity Ω physicalMap (compactRootDomain edge) z))

private theorem compactRootDomain_closed (edge : Option Bool) : IsClosed (compactRootDomain edge) := by
  cases edge
  · exact isClosed_univ
  · exact isClosed_le continuous_const Complex.continuous_im

private theorem compactRootDomain_native (edge : Option Bool) :
    compactRootDomain edge = univ ∨ compactRootDomain edge = boundaryHalfPlane := by
  cases edge
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Actual compact roots indexed injectively by their original ordered
level and genuine concentration point give a physical affine packing on
that same original sequence. Its chart, scale, domain and curve are
literally those chosen from the certificates. No descendants are claimed. -/
theorem exists_compact_physical_root_packing_of_charts
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    {η : Type} [Fintype η] (level : η → Fin (N+1)) (point : η → R2)
    (hUnique : Injective (fun i ↦ (level i, point i)))
    (C : ∀ i, CompactChargedPhysicalRootChart u S.subsequence (S.centre (level i)) (point i)) :
    ∃ δ > 0, ∃ (P : PhysicalAffinePacking u δ (Fintype.card η)) (ι : Fin (Fintype.card η) ≃ η),
      P.subsequence = S.subsequence ∧
      (∀ i n, P.center i n = compactRootPhysicalCenter (C (ι i)).edge
        (S.centre (level (ι i)) n) ((C (ι i)).center n)) ∧
      (∀ i n, P.scale i n = compactRootSignedScale (C (ι i)).edge ((C (ι i)).radius n)) ∧
      (∀ i, P.domain i = compactRootDomain (C (ι i)).edge ∧ P.attachment i = ∅ ∧
        P.map i = (C (ι i)).physicalMap) := by
  classical
  let A (i : η) := ∫ z in compactRootDomain (C i).edge,
    boundaryAreaDensity Ω (C i).physicalMap (compactRootDomain (C i).edge) z
  have hA (i : η) : 0 < A i := (C i).area_pos
  have hex : ∃ δ > 0, ∀ i, δ ≤ A i := by
    by_cases hne : (Finset.univ : Finset η).Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset η) A hne
      exact ⟨A i,hA i,fun j ↦ hmin j (Finset.mem_univ _)⟩
    · exact ⟨1,one_pos,fun i ↦ (hne ⟨i,Finset.mem_univ _⟩).elim⟩
  obtain ⟨δ,hδ,hδA⟩ := hex
  let ι : Fin (Fintype.card η) ≃ η := (Fintype.equivFin η).symm
  let c (i : Fin (Fintype.card η)) (n : ℕ) := compactRootPhysicalCenter (C (ι i)).edge
    (S.centre (level (ι i)) n) ((C (ι i)).center n)
  let r (i : Fin (Fintype.card η)) (n : ℕ) := compactRootSignedScale (C (ι i)).edge ((C (ι i)).radius n)
  let W (i : Fin (Fintype.card η)) := compactRootDomain (C (ι i)).edge
  have hCardUnique (i j : Fin (Fintype.card η)) (hij : i ≠ j) :
      level (ι i) ≠ level (ι j) ∨ point (ι i) ≠ point (ι j) := by
    by_contra! h
    exact hij (ι.injective (hUnique (Prod.ext h.1 h.2)))
  have hTest (m : ℕ) (i : Fin (Fintype.card η)) :=
    (C (ι i)).physical_mass (trimmedBubbleDomain_isCompact (compactRootDomain_closed (C (ι i)).edge) ∅ m)
      (show trimmedBubbleDomain (W i) ∅ m ⊆ W i from
        fun _ hz ↦ hz.1.1)
  let P : PhysicalAffinePacking u δ (Fintype.card η) :=
    { subsequence := S.subsequence
      strict := S.strict_subsequence
      center := c
      scale := r
      domain := W
      domain_native := fun i ↦ compactRootDomain_native (C (ι i)).edge
      attachment := fun _ ↦ ∅
      map := fun i ↦ (C (ι i)).physicalMap
      area_integrable := fun i ↦ (C (ι i)).area_integrable
      area_gap := fun i ↦ hδA (ι i)
      scale_nonzero := fun i ↦ Eventually.of_forall fun n ↦ by
        apply abs_pos.1
        rw [show |r i n| = |(C (ι i)).radius n| from compactRootSignedScale_abs ..]
        exact abs_pos.2 ((C (ι i)).radius_pos n).ne'
      pair := fun i j hij ↦ .distant (compact_ordered_root_charts_distant S (hCardUnique i j hij)
        (C (ι i)).edge (C (ι j)).edge (C (ι i)).correct_edge (C (ι j)).correct_edge
        (C (ι i)).center_tendsto (C (ι j)).center_tendsto (C (ι i)).radius_pos
        (C (ι i)).radius_tendsto (C (ι j)).radius_tendsto)
      native_test := fun m i ↦ (hTest m i).1
      native_test_area := fun m i ↦ (hTest m i).2 }
  exact ⟨δ,hδ,P,ι,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ ⟨rfl,rfl,rfl⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_physical_root_packing_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_physical_root_packing_of_charts
