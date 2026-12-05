module

public import JainFirst.Unconditional.CylindricalEndData.Selection.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Main
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Main
public import JainFirst.Unconditional.CylindricalEndData.Escape.Main
public import JainFirst.Unconditional.CylindricalRegularity.Interfaces

/-!
# The selection of the regular end tuple: proofs (agent `ets`)

Blueprint action `cylindrical-test-curves--end-data-regularity`. Combines the two finished residual packages, which
are not edited: `FalseEnd.falseEndResidualRegularity` / `falseEndRegular_allStages` / `falseEndWeightCap` and
`ImageEnd.imageEndResidualRegularity` / `imageEndRegular_allStages` / `imageEndWeightCap`.

* **Classification of the used indices** (`endIndex_classification`, from the definition
  `endIndex e s = ![(insert e s, true), (s, false), (insert e s, false)]`): every `endIndex edge s k` is a false
  index `(s', false)` or the image index `imageIndex edge s' = (insert edge s', true)`; the used indices are exactly
  `{i | i.2 = false ∨ edge ∈ i.1}` (`usedEndIndices_eq`). No used index is outside the two packages.
* `endTupleRegular_iff_endDataRegular_of_seed`: shape check — with the seed in place of the member, the tuple
  predicate is literally the seed-typed `CylindricalRegularity.EndDataRegular`.
* `endTupleRegular_iff_false_image`: the regularity of the end tuple of `Q(p)` is exactly the regularity of all false
  ends and all image ends of `Q(p)`.
* `endTupleResidual : EndTupleResidual …` — the action: the intersection of the two residual sets (each already one
  set for all finitely many stages) is residual.
* `endTupleWeightCap : EndTupleWeightCap …` — the minimum of the false-end cap and the image-end cap.
* `endTupleResidual_of_collarEscapes`, `endTuple_at_height` (the ∀-chain at a given height, no selector), and the
  consumer fits `exists_endTupleRegular_mem_open`, `exists_endTupleRegular_mem_ball` (residual sets are dense).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.Selection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape
open JainFirst.Unconditional.CylindricalEndData.FalseEnd JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## The used end indices -/

theorem endIndex_zero (s : Finset E) : endIndex edge s 0 = imageIndex edge s := rfl

theorem endIndex_one (s : Finset E) : endIndex edge s 1 = (s, false) := rfl

theorem endIndex_two (s : Finset E) : endIndex edge s 2 = (insert edge s, false) := rfl

/-- **Classification of the used indices.** Every end index used by the cylinder is a false index or the image
index of some stage: `k = 0` gives `imageIndex edge s`, `k = 1` gives `(s, false)`, `k = 2` gives
`(insert edge s, false)`. -/
theorem endIndex_classification (s : Finset E) (k : Fin 3) :
    (∃ s' : Finset E, endIndex edge s k = (s', false)) ∨
      ∃ s' : Finset E, endIndex edge s k = imageIndex edge s' := by
  fin_cases k
  · exact Or.inr ⟨s, endIndex_zero edge s⟩
  · exact Or.inl ⟨s, endIndex_one edge s⟩
  · exact Or.inl ⟨insert edge s, endIndex_two edge s⟩

/-- **The used indices are all false indices and the true indices containing `edge`.** -/
theorem usedEndIndices_eq : UsedEndIndices edge = {i : Finset E × Bool | i.2 = false ∨ edge ∈ i.1} := by
  ext ⟨t, b⟩
  constructor
  · rintro ⟨⟨s, k⟩, h⟩
    rcases endIndex_classification edge s k with ⟨s', h'⟩ | ⟨s', h'⟩
    · have h'' : (s', false) = (t, b) := h'.symm.trans h
      exact Or.inl (congrArg Prod.snd h'').symm
    · have h'' : imageIndex edge s' = (t, b) := h'.symm.trans h
      have ht : insert edge s' = t := congrArg Prod.fst h''
      refine Or.inr ?_
      show edge ∈ t
      rw [← ht]
      exact Finset.mem_insert_self edge s'
  · intro h
    cases b
    · exact ⟨(t, 1), endIndex_one edge t⟩
    · have he : edge ∈ t := h.resolve_left (by simp)
      refine ⟨(t, 0), ?_⟩
      show endIndex edge t 0 = (t, true)
      rw [endIndex_zero edge t]
      show (insert edge t, true) = (t, true)
      rw [Finset.insert_eq_of_mem he]

/-! ## The tuple predicate and the per-index predicate (arbitrary boundary structures) -/

section General

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- The tuple predicate is the per-index predicate at every `endIndex edge s k`. -/
theorem endTupleRegular_iff {a : D → Vec3} {U : Set Pt} (Q : EndFamily hRef upper hUpper a U) (p : Λ)
    (δ : ℝ) :
    EndTupleRegular G φ edge hRef upper hUpper hR a U Q p δ ↔
      ∀ (s : Finset E) (k : Fin 3),
        EndIndexRegular G φ edge hRef upper hUpper hR a U Q p (endIndex edge s k) δ :=
  Iff.rfl

/-- The tuple predicate is the per-index predicate at every used index. -/
theorem endTupleRegular_iff_used {a : D → Vec3} {U : Set Pt} (Q : EndFamily hRef upper hUpper a U) (p : Λ)
    (δ : ℝ) :
    EndTupleRegular G φ edge hRef upper hUpper hR a U Q p δ ↔
      ∀ i ∈ UsedEndIndices edge, EndIndexRegular G φ edge hRef upper hUpper hR a U Q p i δ := by
  rw [endTupleRegular_iff]
  constructor
  · rintro h _ ⟨⟨s, k⟩, rfl⟩
    exact h s k
  · exact fun h s k ↦ h _ ⟨(s, k), rfl⟩

/-- Transport of the per-index predicate along an equality of indices. -/
theorem EndIndexRegular.of_index_eq {a : D → Vec3} {U : Set Pt} {Q : EndFamily hRef upper hUpper a U} {p : Λ}
    {δ : ℝ} {i j : Finset E × Bool} (h : i = j)
    (H : EndIndexRegular G φ edge hRef upper hUpper hR a U Q p j δ) :
    EndIndexRegular G φ edge hRef upper hUpper hR a U Q p i δ := by
  subst h
  exact H

/-- **Exact shape.** At a parameter whose members are the seeds, the tuple predicate is literally the seed-typed
`CylindricalRegularity.EndDataRegular` (`CylindricalRegularity/Interfaces.lean:326`): `EndTupleRegular` is that
predicate with `Q.data p` in place of the seed `originalHeightData … a`. (A shape check only: no regularity of the
seed is asserted, and the selected `p*` is not `0`.) -/
theorem endTupleRegular_iff_endDataRegular_of_seed {a : D → Vec3} {U : Set Pt}
    (Q : EndFamily hRef upper hUpper a U) (p : Λ) (δ : ℝ)
    (hseed : ∀ i, Q.data p i = originalHeightData hRef upper hUpper a i) :
    EndTupleRegular G φ edge hRef upper hUpper hR a U Q p δ ↔
      CylindricalRegularity.EndDataRegular G φ edge hRef upper hUpper hR a δ := by
  have h : Q.data p = originalHeightData hRef upper hUpper a := funext hseed
  unfold EndTupleRegular CylindricalRegularity.EndDataRegular
  rw [h]

/-- The shape check at `p = 0` for an end family with the member properties (`Q.data 0 = P a`). -/
theorem endTupleRegular_zero_iff_endDataRegular {a : D → Vec3} {U : Set Pt}
    {Q : EndFamily hRef upper hUpper a U} (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q) (δ : ℝ) :
    EndTupleRegular G φ edge hRef upper hUpper hR a U Q 0 δ ↔
      CylindricalRegularity.EndDataRegular G φ edge hRef upper hUpper hR a δ :=
  endTupleRegular_iff_endDataRegular_of_seed G φ edge hR Q 0 δ fun i ↦ (hQ 0 i).2.2.2.2.1

end General

/-! ## The two packages at the manuscript structures -/

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- The false end of `FalseEnd` is the per-index predicate at `(s, false)`. -/
theorem endIndexRegular_false_iff {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (p : Λ)
    (s : Finset E) (δ : ℝ) :
    EndIndexRegular G φ edge hJ₀ Up hUp hR a U Q p (s, false) δ ↔ FalseEndRegular G φ edge hR a U Q p s δ := by
  constructor
  · intro h x y u hu
    exact h u hu
  · intro h x y u hu
    exact h x y u hu

/-- The image end of `ImageEnd` is the per-index predicate at `imageIndex edge s`. -/
theorem endIndexRegular_image_iff {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (p : Λ)
    (s : Finset E) (δ : ℝ) :
    EndIndexRegular G φ edge hJ₀ Up hUp hR a U Q p (imageIndex edge s) δ ↔
      ImageEndRegular G φ edge hR a U Q p s δ := by
  constructor
  · intro h x y u hu
    exact h u hu
  · intro h x y u hu
    exact h x y u hu

/-- **The end tuple is exactly the false ends and the image ends.** -/
theorem endTupleRegular_iff_false_image {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) (p : Λ)
    (δ : ℝ) :
    EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ ↔
      (∀ s : Finset E, FalseEndRegular G φ edge hR a U Q p s δ) ∧
        ∀ s : Finset E, ImageEndRegular G φ edge hR a U Q p s δ := by
  rw [endTupleRegular_iff]
  constructor
  · intro h
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · exact (endIndexRegular_false_iff G φ edge hR Q p s δ).1
        (EndIndexRegular.of_index_eq G φ edge hR (endIndex_one edge s).symm (h s 1))
    · exact (endIndexRegular_image_iff G φ edge hR Q p s δ).1
        (EndIndexRegular.of_index_eq G φ edge hR (endIndex_zero edge s).symm (h s 0))
  · rintro ⟨hF, hI⟩ s k
    rcases endIndex_classification edge s k with ⟨s', h⟩ | ⟨s', h⟩
    · exact EndIndexRegular.of_index_eq G φ edge hR h
        ((endIndexRegular_false_iff G φ edge hR Q p s' δ).2 (hF s'))
    · exact EndIndexRegular.of_index_eq G φ edge hR h
        ((endIndexRegular_image_iff G φ edge hR Q p s' δ).2 (hI s'))

/-! ## The action -/

/-- **The action `cylindrical-test-curves--end-data-regularity`.** The residual set of `falseEndRegular_allStages`
(all false indices) and that of `imageEndRegular_allStages` (all image indices) intersect in a residual set; on it
the whole end tuple is regular (`endTupleRegular_iff_false_image`). -/
theorem endTupleResidual : EndTupleResidual G φ edge hR := by
  intro a hEnd hFinite U hU Q hVis δ hW
  have hVisF : ∀ (p : Λ) (s : Finset E),
      EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (s, false)) (s, false) := by
    intro p s
    have h := hVis p s 1
    rwa [endIndex_one] at h
  have hVisI : ∀ (p : Λ) (s : Finset E),
      EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s) := by
    intro p s
    have h := hVis p s 0
    rwa [endIndex_zero] at h
  have hF := falseEndRegular_allStages G φ edge hR (falseEndResidualRegularity G φ edge hR) a
    (fun s ↦ hEnd (s, false)) U hU Q hVisF δ hW.1
  have hI := imageEndRegular_allStages G φ edge hR (imageEndResidualRegularity G φ edge hR) a
    (fun s ↦ hEnd (imageIndex edge s)) (fun s ↦ hFinite (imageIndex edge s)) U hU Q hVisI δ hW.2
  filter_upwards [hF, hI] with p hpF hpI
  exact (endTupleRegular_iff_false_image G φ edge hR Q p δ).2 ⟨hpF, hpI⟩

/-- **Below the minimum of the two caps both weight properties hold.** -/
theorem endTupleWeight_of_lt_min {a : D → Vec3} {U : Set Pt} (Q : EndFamily hJ₀ Up hUp a U) {εF εI : ℝ}
    (hF : ∀ δ : ℝ, 0 < δ → δ < εF → FalseEndWeight G φ edge hR a U Q δ)
    (hI : ∀ δ : ℝ, 0 < δ → δ < εI → ImageEndWeight G φ edge hR a U Q δ) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ < min εF εI) : EndTupleWeight G φ edge hR a U Q δ :=
  ⟨hF δ hδ (hδε.trans_le (min_le_left _ _)), hI δ hδ (hδε.trans_le (min_le_right _ _))⟩

/-- **The cap**: the minimum of the false-end cap of the height (`falseEndWeightCap`) and the image-end cap of the
height and the collar (`imageEndWeightCap`). -/
theorem endTupleWeightCap : EndTupleWeightCap G φ edge hR := by
  intro a hEnd hFinite U hU
  obtain ⟨εF, hεF, hF⟩ := falseEndWeightCap G φ edge hR a fun s ↦ hEnd (s, false)
  obtain ⟨εI, hεI, hI⟩ := imageEndWeightCap G φ edge hR a (fun s ↦ hEnd (imageIndex edge s))
    (fun s ↦ hFinite (imageIndex edge s)) U hU
  exact ⟨min εF εI, lt_min hεF hεI, fun Q δ hδ hδβ ↦
    endTupleWeight_of_lt_min G φ edge hR Q (hF U hU Q) (hI Q) hδ hδβ⟩

/-- **The action with the stronger collar hypothesis** `CollarEscapes` (the conclusion of `escapeNeighbourhood`
for collars inside the escape neighbourhood). -/
theorem endTupleResidual_of_collarEscapes (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt) (hU : EndCollar G edge hJ₀ Up hUp hR a U) (hCE : CollarEscapes G edge hJ₀ Up hUp hR a U)
    (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ) (hW : EndTupleWeight G φ edge hR a U Q δ) :
    ∀ᶠ p in residual Λ, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ :=
  endTupleResidual G φ edge hR a hEnd hFinite U hU Q (fun p s k ↦ (hCE Q p (endIndex edge s k)).2) δ hW

/-- **The ∀-chain at a given height** (no selector). At every height with the compact end hypotheses — in
particular the retained one — the escape neighbourhood `N` of `escapeNeighbourhood` has: for every collar
`U ⊆ N` a cap `β > 0` (chosen before the end family) such that for every end family `Q` over `U` and every weight
`0 < δ < β`, `δ` has both weight properties and residually many parameters make the end tuple of `Q(p)` regular. -/
theorem endTuple_at_height (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) :
    ∃ N : Set Pt, N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ Up hUp hR a) ∧
      ∀ U ⊆ N, EndCollar G edge hJ₀ Up hUp hR a U →
        ∃ β > (0 : ℝ), ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), 0 < δ → δ < β →
          EndTupleWeight G φ edge hR a U Q δ ∧
            ∀ᶠ p in residual Λ, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ := by
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ Up hUp hR a hEnd hFinite
  refine ⟨N, hN, fun U hUN hU ↦ ?_⟩
  obtain ⟨β, hβ, hcap⟩ := endTupleWeightCap G φ edge hR a hEnd hFinite U hU
  refine ⟨β, hβ, fun Q δ hδ hδβ ↦ ⟨hcap Q δ hδ hδβ, ?_⟩⟩
  exact endTupleResidual_of_collarEscapes G φ edge hR a hEnd hFinite U hU (hEsc U hUN hU) Q δ
    (hcap Q δ hδ hδβ)

/-! ## Consumer fits: the residual set is dense -/

/-- **A regular parameter in every nonempty open set** of the parameter space (the residual set is dense, Baire). -/
theorem exists_endTupleRegular_mem_open {a : D → Vec3} {U : Set Pt} {Q : EndFamily hJ₀ Up hUp a U} {δ : ℝ}
    (h : ∀ᶠ p in residual Λ, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ) {O : Set Λ} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ p ∈ O, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ := by
  obtain ⟨p, hp, hpO⟩ := (dense_of_mem_residual h).exists_mem_open hO hne
  exact ⟨p, hpO, hp⟩

/-- **The selection `p*` in a prescribed ball.** With the hypotheses of the action, every ball of the parameter
space contains a parameter `p*` at which the whole end tuple of `Q(p*)` is regular at the weight `δ`. -/
theorem exists_endTupleRegular_mem_ball (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt) (hU : EndCollar G edge hJ₀ Up hUp hR a U) (Q : EndFamily hJ₀ Up hUp a U)
    (hVis : ∀ (p : Λ) (s : Finset E) (k : Fin 3),
      EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (endIndex edge s k)) (endIndex edge s k))
    (δ : ℝ) (hW : EndTupleWeight G φ edge hR a U Q δ) (c : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ ball c r, EndTupleRegular G φ edge hJ₀ Up hUp hR a U Q p δ :=
  exists_endTupleRegular_mem_open G φ edge hR
    (endTupleResidual G φ edge hR a hEnd hFinite U hU Q hVis δ hW) isOpen_ball (nonempty_ball.2 hr)

end JainFirst.Unconditional.CylindricalEndData.Selection
