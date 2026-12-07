module

public import JainFirst.Unconditional.CylindricalEndBlocks.Main
public import JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned

/-!
# Unconditional `IsolatedStrip` / `StageCounts` identification for `end-blocks`

Connects the unconditional `indexOneQuotient` diagonal-block assembly (`Main.lean`, `FullIndex.lean`,
`SelfParity.lean`) with the native zero-recovery theorem
`NativeCylindricalIsolated.isolated_set_eq_indexOneQuotient`
(`NativeCylindricalIsolatedFinitenessAligned.lean`, merged in `25cdf60d`).

On the **single** selected regular cylindrical tuple `(β, rate, δ, F, aL, pStar, S, bStar)` returned
by `select_originalPacket_regularCylindricalMembers_rigidFinite` (ONE call via
`selected_regular_endBlocks`; nothing is re-selected):

1. For every ordered pair of chords `(i, o)` — **including self-loops `i = o` and incoming
   cross-block pairs** — isolated orbits in the literal native nonstationary translation quotient
   `StripModuli i o` coincide identically with `indexOneQuotient` on both outgoing (`∀ s`) and
   incoming (`∀ s, edge ∉ s`, including `s = ∅`) profiles.
2. Self-loops are empty (`IsEmpty (IsolatedStrip x x)`) on both ambient profiles and on all three
   isolated ends `Q.data pStar (endIndex edge s k)`.
3. `Finite (IsolatedStrip i o)` holds **unconditionally for all `(i, o)`** on both ambient profiles
   (outgoing, incoming diagonal, incoming cross `torus → anti`, forbidden `anti → torus`, and
   `i = o`) and on all isolated ends `Q.data pStar (endIndex edge s k)`.
4. Isolated orbits on each isolated end `Q.data pStar (endIndex edge s k)` coincide identically with
   the intrinsic, frame/parameter/selection-independent `outgoingEndIndexOneQuotient` /
   `incomingEndIndexOneQuotient`.
5. `selected_regular_endBlocks_isolated` discharges the literal `IsolatedStrip` outgoing block
   identification and literal `IsolatedStrip` / `StageCounts.differential` incoming upper-triangular
   identification (all 3 evaluation forms: paper-restriction, `nativeTraceEndModuliEvaluation`, and
   pairwise graph `stageExponent G φ`, plus zero forbidden `anti → torus` entry), together with
   exact equality between the `IsolatedStrip` and `indexOneQuotient` differentials, exact
   `(A) = (B) = (C)` full index equality, and pinned non-vacuous diagonal Fredholm index splits at
   the retained weight `δ`, with **zero** remaining finiteness, regularity, energy–index, or
   local-recovery hypotheses.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalBroken.Characters
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.NativeCylindricalIsolated
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.RetainedMember

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option quotPrecheck false

local instance endBlocksIsoFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksIsoVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksIsoSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksIsoProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

private lemma homeomorph_isOpen_singleton_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X) :
    IsOpen ({h x} : Set Y) ↔ IsOpen ({x} : Set X) :=
  ⟨fun ho ↦ by
      have hp : h ⁻¹' ({h x} : Set Y) = {x} := by
        ext z; simp [h.injective.eq_iff]
      simpa only [hp] using ho.preimage h.continuous,
    fun ho ↦ by
      simpa only [Set.image_singleton] using h.isOpen_image.mpr ho⟩

/-- Weighted differentials defined over two pointwise-equivalent subtype predicates on the same
base carrier with the same weight function are literally equal as linear maps. -/
theorem weightedDifferential_subtype_eq_of_iff {K α : Type*} [CommRing K] [Fintype α]
    [DecidableEq α] {M : α → α → Type*}
    (P Q : ∀ {x y : α}, M x y → Prop)
    (hPQ : ∀ {x y : α} (q : M x y), P q ↔ Q q)
    [∀ x y, Fintype {q : M x y // P q}]
    [∀ x y, Fintype {q : M x y // Q q}]
    (w : ∀ {x y : α}, M x y → K) :
    weightedDifferential (fun x y ↦ {q : M x y // P q}) (fun q ↦ w q.val) =
      weightedDifferential (fun x y ↦ {q : M x y // Q q}) (fun q ↦ w q.val) := by
  apply LinearMap.ext; intro v
  exact weightedDifferential_congr_eq (Equiv.refl α)
    (fun x y ↦ {q : M x y // P q}) (fun q ↦ w q.val)
    (fun x y ↦ {q : M x y // Q q}) (fun q ↦ w q.val)
    (fun _ _ ↦ Equiv.subtypeEquivRight (fun q ↦ hPQ q))
    (fun _ _ _ ↦ rfl) v

section IsolatedIndexCarrier

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "C₀" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "OutC" p:max s:max b:max =>
  HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)
local notation "InC" p:max s:max b:max =>
  HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)
local notation "EndC" p:max i:max =>
  HamiltonianChord (Q.data p i) G.vertexConstraint (EndSup i)

local instance endBlocksIsoCarrierTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance endBlocksIsoCarrierTraceManifoldInst :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- At any regular outgoing retained cylindrical member (`η ≤ r`), isolated native orbits coincide
pointwise with `indexOneQuotient` for **all** ordered chord pairs `(i, o)` (including `i = o`). -/
theorem retainedData_outgoing_isolated_iff_indexOne
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel δ)
    {i o : OutC p s b} (q : StripModuli i o) :
    IsOpen ({q} : Set (StripModuli i o)) ↔
      q ∈ indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) sel i o := by
  have hEq := isolated_set_eq_indexOneQuotient (RemainingDart edge)
    (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding_range edge hR s) sel
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
    (upperEmbedding_isLagrangian edge hR s)
    hηr hReg i o
  exact Set.ext_iff.mp hEq q

/-- At any regular incoming retained cylindrical member (`η ≤ r`), isolated native orbits coincide
pointwise with `indexOneQuotient` for **all** ordered chord pairs `(i, o)` (including `i = o` and
cross-block pairs). -/
theorem retainedData_incoming_isolated_iff_indexOne
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel δ)
    {i o : InC p s b} (q : StripModuli i o) :
    IsOpen ({q} : Set (StripModuli i o)) ↔
      q ∈ indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) sel i o := by
  have hEq := isolated_set_eq_indexOneQuotient (RemainingDart edge)
    (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_range edge hR s) sel
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_isLagrangian edge hR s)
    hηr hReg i o
  exact Set.ext_iff.mp hEq q

/-- Self-loop isolated strip carrier is empty on every regular outgoing cylindrical member. -/
theorem retainedData_outgoing_isolated_self_isEmpty
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel δ)
    (x : OutC p s b) : IsEmpty (IsolatedStrip x x) := by
  refine ⟨fun q ↦ ?_⟩
  have hmem := (retainedData_outgoing_isolated_iff_indexOne hQ W p s b sel hηr hReg q.val).mp q.2
  rw [retainedData_outgoing_indexOneQuotient_self_eq_empty hQ W p s b sel x] at hmem
  exact hmem

/-- Self-loop isolated strip carrier is empty on every regular incoming cylindrical member
(`edge ∉ s`, including `s = ∅`). -/
theorem retainedData_incoming_isolated_self_isEmpty
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel δ)
    (x : InC p s b) : IsEmpty (IsolatedStrip x x) := by
  refine ⟨fun q ↦ ?_⟩
  have hmem := (retainedData_incoming_isolated_iff_indexOne hQ W p s b sel hηr hReg q.val).mp q.2
  rw [retainedData_incoming_indexOneQuotient_self_eq_empty hQ W p s he b sel x] at hmem
  exact hmem

/-- On every isolated outgoing end `Q.data p (s, true)`, isolated native orbits coincide pointwise
with the intrinsic `outgoingEndIndexOneQuotient` for **all** `(x, y)` (including `x = y`). -/
theorem outgoingEnd_isolated_iff_endIndexOne
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel δ)
    {x y : EndC p (endIndex edge s 0)} (q : StripModuli x y) :
    IsOpen ({q} : Set (StripModuli x y)) ↔
      q ∈ outgoingEndIndexOneQuotient hQ W p s x y := by
  have h1 := (homeomorph_isOpen_singleton_iff (outgoingFullModuliHomeomorph hQ W p s b) q).symm
  have h2 := retainedData_outgoing_isolated_iff_indexOne hQ W p s b sel hηr hReg
    (outgoingFullModuliHomeomorph hQ W p s b q)
  have h3 := (outgoingFullModuli_indexOneQuotient_iff hQ W p s b sel q).symm
  exact h1.trans (h2.trans h3)

/-- On every isolated incoming end `Q.data p (endIndex edge s i.succ)` (`edge ∉ s`, including
`s = ∅`), isolated native orbits coincide pointwise with the intrinsic
`incomingEndIndexOneQuotient` for **all** `(x, y)` (including `x = y`). -/
theorem incomingEnd_isolated_iff_endIndexOne
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel δ)
    {x y : EndC p (endIndex edge s i.succ)} (q : StripModuli x y) :
    IsOpen ({q} : Set (StripModuli x y)) ↔
      q ∈ incomingEndIndexOneQuotient hQ W p s he i x y := by
  have h1 := (homeomorph_isOpen_singleton_iff (incomingFullModuliHomeomorph hQ W p s he b i) q).symm
  have h2 := retainedData_incoming_isolated_iff_indexOne hQ W p s b sel hηr hReg
    (incomingFullModuliHomeomorph hQ W p s he b i q)
  have h3 := (incomingFullModuli_indexOneQuotient_iff hQ W p s he b i sel q).symm
  exact h1.trans (h2.trans h3)

/-- Self-loop isolated strip carrier is empty on every isolated outgoing end `Q.data p (s, true)`
whenever an aligned regular outgoing cylindrical member exists at `(p, s)`. -/
theorem outgoingEnd_isolated_self_isEmpty
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel δ)
    (x : EndC p (endIndex edge s 0)) : IsEmpty (IsolatedStrip x x) :=
  ⟨fun q ↦ (retainedData_outgoing_isolated_self_isEmpty hQ W p s b sel hηr hReg _).elim
    (outgoingFullIsolatedHomeomorph hQ W p s b q)⟩

/-- Self-loop isolated strip carrier is empty on every isolated incoming end
`Q.data p (endIndex edge s i.succ)` (`edge ∉ s`, including `s = ∅`). -/
theorem incomingEnd_isolated_self_isEmpty
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {r η δ : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hηr : η ≤ r)
    (hReg : AllStripsRegular (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel δ)
    (x : EndC p (endIndex edge s i.succ)) : IsEmpty (IsolatedStrip x x) :=
  ⟨fun q ↦ (retainedData_incoming_isolated_self_isEmpty hQ W p s he b sel hηr hReg _).elim
    (incomingFullIsolatedHomeomorph hQ W p s he b i q)⟩

end IsolatedIndexCarrier

/-! ## Unconditional same-witness closing theorem on `IsolatedStrip` & `StageCounts.differential` -/

section SelectedIsolatedEndBlocks

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRefM" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "P₀" => originalHeightData hRefM Up hUp a (∅, false)
local notation "Moved" => originalMovedLower G hRefM Up hUp a
local notation "C₀" => compactSupport edge Moved
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "hSmall" => Fact.out (p := R < 1 / 8)

local instance endBlocksIsoSelectedTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance endBlocksIsoSelectedTraceManifoldInst :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Unconditional `IsolatedStrip` finiteness for ALL ordered chord pairs (including `i = o` and
incoming cross-block pairs)** on both ambient profiles and all isolated ends at a selected regular
member. -/
theorem selectedStageIsolatedFinite_all
    {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ T S s b)
    (hRF : SelectedStageRigidFinite hQ T S s b) :
    (∀ i o : HamiltonianChord (retainedData hQ T p s b) (L₀ (WB).outgoingProfile) (L₁ s),
      Finite (IsolatedStrip i o)) ∧
    (∀ x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0)), Finite (IsolatedStrip x y)) ∧
    (edge ∉ s →
      (∀ i o : HamiltonianChord (retainedData hQ T p s b) (L₀ (WB).incomingProfile) (L₁ s),
        Finite (IsolatedStrip i o)) ∧
      ∀ (i : Fin 2) (x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
        (EndSup (endIndex edge s i.succ))), Finite (IsolatedStrip x y)) := by
  obtain ⟨hOutIdx, hOutEndIdx, hInAll⟩ := selectedStageRigidFinite_all hQ T S s b hRF
  refine ⟨fun i o ↦ ?_, fun x y ↦ ?_, fun he ↦ ?_⟩
  · have _ : Finite {q : StripModuli i o // q ∈ indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) (S.outSelect s b) i o} := (hOutIdx i o).to_subtype
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun q ↦
      (retainedData_outgoing_isolated_iff_indexOne hQ T p s b
        (S.outSelect s b) (S.outLimit_le s) hReg.1 q).symm)
  · have _ : Finite {q : StripModuli x y // q ∈ outgoingEndIndexOneQuotient hQ T p s x y} :=
      (hOutEndIdx x y).to_subtype
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun q ↦
      (outgoingEnd_isolated_iff_endIndexOne hQ T p s b
        (S.outSelect s b) (S.outLimit_le s) hReg.1 q).symm)
  · obtain ⟨hInIdx, hInEndIdx⟩ := hInAll he
    refine ⟨fun i o ↦ ?_, fun i x y ↦ ?_⟩
    · have _ : Finite {q : StripModuli i o // q ∈ indexOneQuotient (RemainingDart edge)
          (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding_range edge hR s) (S.inSelect s he b) i o} := (hInIdx i o).to_subtype
      exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun q ↦
        (retainedData_incoming_isolated_iff_indexOne hQ T p s b
          (S.inSelect s he b) (S.inLimit_le s he) (hReg.2 he) q).symm)
    · have _ : Finite {q : StripModuli x y // q ∈ incomingEndIndexOneQuotient hQ T p s he i x y} :=
        (hInEndIdx i x y).to_subtype
      exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun q ↦
        (incomingEnd_isolated_iff_endIndexOne hQ T p s he b i
          (S.inSelect s he b) (S.inLimit_le s he) (hReg.2 he) q).symm)

set_option maxHeartbeats 4000000

/-- **Unconditional same-witness closing theorem of `end-blocks` on BOTH literal `IsolatedStrip` /
`StageCounts.differential` AND `indexOneQuotient`:** takes the exact same inputs as
`select_originalPacket_regularCylindricalMembers_rigidFinite` (ONE call via
`selected_regular_endBlocks`; ZERO extra regularity, finiteness, energy–index, or local-recovery
hypotheses) and produces one single `(β, rate, δ, F, aL, pStar, S, bStar)` carrying:

1. All upstream regularity, `SelectedStageEnergyIndex`, and `SelectedStageRigidFinite` witnesses.
2. Pointwise carrier identity `IsOpen {q} ↔ q ∈ indexOneQuotient` on both ambient profiles and
   `IsOpen {q} ↔ q ∈ {outgoing,incoming}EndIndexOneQuotient` on all isolated ends (`∀ x y`,
   including `x = y`).
3. Empty self-loop isolated carriers `IsEmpty (IsolatedStrip x x)` on both ambient profiles and all
   three isolated ends, plus empty forbidden `anti → torus` strip carrier.
4. Unconditional `Finite (IsolatedStrip i o)` for **all** ordered chord pairs `(i, o)` (including
   `i = o`, diagonal, cross-block `torus → anti`, and forbidden `anti → torus`) on both ambient
   profiles and all isolated ends `Q.data pStar (endIndex edge s k)`.
5. **Unconditional outgoing `IsolatedStrip` block identification** (`∀ s`, `∀ f : E → Kˣ`):
   exact paper-restriction equality, `nativeTraceEndModuliEvaluation` diagonal-unit isomorphism,
   and literal equality of the `IsolatedStrip` and `indexOneQuotient` differentials.
6. **Unconditional incoming `IsolatedStrip` & literal `StageCounts.differential` upper-triangular
   identification** (`∀ s, edge ∉ s`, including `s = ∅`, `∀ f : E → Kˣ`):
   - exact paper-restriction equality with `triangular dAntiPaper cross dTorusPaper`,
   - diagonal-unit isomorphism with `triangular dAntiNat crossNat dTorusNat`,
   - diagonal-unit isomorphism with literal `StageCounts.differential`
     (`triangular (cAnti.differential f) cross' (cTorus.differential f)`, weighted by
     `stageExponent G φ`),
   - exact vanishing of the forbidden `(inr y, inl x)` matrix entry,
   - and literal equality of the `IsolatedStrip` and `indexOneQuotient` differentials on ambient
     and both diagonal ends.
7. Exact `(A) = (B) = (C)` full index equality `levelIndex = {outgoing,incoming}EndRoundIndex` and
   exact pinned non-vacuous diagonal Fredholm index split at the retained weight `δ`. -/
theorem selected_regular_endBlocks_isolated
    (hU : EndCollar G edge hRefM Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRefM Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (endAllowed : Set HilbertParameters)
    (hEndOpen : IsOpen endAllowed) (hEndNe : endAllowed.Nonempty)
    (allowed : Finset E → Set HilbertParameters)
    (hOpen : ∀ s, IsOpen (allowed s)) (hNe : ∀ s, (allowed s).Nonempty) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ ∧
        RetainedStationaryRegularAt hQ T δ ∧
        (∀ p : HilbertParameters, RetainedCrossRegularAt hQ T δ p) ∧
        ∃ pStar ∈ endAllowed,
          EndTupleRegular G φ edge hRefM Up hUp hR a U Q pStar δ ∧
          SelectedDiagonalLevelRegularAt hQ T pStar δ ∧
          ∃ (S : RetainedSelectionWindows hQ T pStar δ) (bStar : Finset E → HilbertParameters),
            (∀ s, bStar s ∈ allowed s) ∧
            (∀ s, SelectedStageParameterRegular hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageEnergyIndex hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageRigidFinite hQ T S s (bStar s)) ∧
            -- (1) Exact carrier identity `IsolatedStrip ↔ indexOneQuotient` (all pairs incl. `i = o`)
            (∀ (s : Finset E),
              (∀ {i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s)} (q : StripModuli i o),
                IsOpen ({q} : Set (StripModuli i o)) ↔
                  q ∈ indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.outSelect s (bStar s)) i o) ∧
              (∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0))} (q : StripModuli x y),
                IsOpen ({q} : Set (StripModuli x y)) ↔
                  q ∈ outgoingEndIndexOneQuotient hQ T pStar s x y) ∧
              ∀ he : edge ∉ s,
                (∀ {i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s)} (q : StripModuli i o),
                  IsOpen ({q} : Set (StripModuli i o)) ↔
                    q ∈ indexOneQuotient (RemainingDart edge)
                      (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                      (upperEmbedding edge hR s)
                      (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                      (S.inSelect s he (bStar s)) i o) ∧
                ∀ (i : Fin 2) {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ))
                    G.vertexConstraint (EndSup (endIndex edge s i.succ))} (q : StripModuli x y),
                  IsOpen ({q} : Set (StripModuli x y)) ↔
                    q ∈ incomingEndIndexOneQuotient hQ T pStar s he i x y) ∧
            -- (2) Empty self-loops everywhere & empty forbidden anti → torus carrier
            (∀ (s : Finset E),
              (∀ x : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s), IsEmpty (IsolatedStrip x x)) ∧
              (∀ x : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0)), IsEmpty (IsolatedStrip x x)) ∧
              ∀ he : edge ∉ s,
                (∀ x : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s), IsEmpty (IsolatedStrip x x)) ∧
                (∀ (i : Fin 2) (x : HamiltonianChord (Q.data pStar (endIndex edge s i.succ))
                    G.vertexConstraint (EndSup (endIndex edge s i.succ))),
                  IsEmpty (IsolatedStrip x x)) ∧
                (∀ (x : HamiltonianChord (Q.data pStar (insert edge s, false)) G.vertexConstraint
                    (edgeStage (insert edge s)))
                  (y : HamiltonianChord (Q.data pStar (s, false)) G.vertexConstraint
                    (edgeStage s)),
                  IsEmpty (Strip (retainedData hQ T pStar s (bStar s))
                    (incomingChordSumEquiv hQ T pStar s he (bStar s) (Sum.inl x))
                    (incomingChordSumEquiv hQ T pStar s he (bStar s) (Sum.inr y))))) ∧
            -- (3) Unconditional `IsolatedStrip` finiteness for ALL `(i, o)` (incl. `i = o` & cross)
            (∀ (s : Finset E),
              (∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s), Finite (IsolatedStrip i o)) ∧
              (∀ x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0)), Finite (IsolatedStrip x y)) ∧
              (edge ∉ s →
                (∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s), Finite (IsolatedStrip i o)) ∧
                ∀ (i : Fin 2) (x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ))
                    G.vertexConstraint (EndSup (endIndex edge s i.succ))),
                  Finite (IsolatedStrip x y))) ∧
            -- (4) Unconditional outgoing `IsolatedStrip` block identification + equality with `indexOne`
            (∀ (s : Finset E) (f : E → JainFirst.Pairwise.Kˣ),
              ∃ (hFinEnd : ∀ x y : HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0)), Finite (IsolatedStrip x y))
                (hFinIdx : ∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s),
                  (indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.outSelect s (bStar s)) i o).Finite),
                let _ : Fintype (HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0))) :=
                  @Fintype.ofFinite _ (member_endChords_finite hQ pStar (endIndex edge s 0))
                let _ : Fintype (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s)) :=
                  Fintype.ofEquiv _ (outgoingFullChordEquiv hQ T pStar s (bStar s))
                let _ : ∀ x y : HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0)),
                    Fintype (IsolatedStrip x y) :=
                  fun x y ↦ @Fintype.ofFinite _ (hFinEnd x y)
                let _ : ∀ x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s), Fintype (IsolatedStrip x y) :=
                  fun x y ↦ @Fintype.ofFinite _
                    (outgoing_ambient_isolated_finite hQ T pStar s (bStar s) hFinEnd x y)
                let _ : ∀ x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s),
                    Fintype {q : StripModuli x y //
                      q ∈ indexOneQuotient (RemainingDart edge)
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                        (upperEmbedding edge hR s)
                        (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                        (S.outSelect s (bStar s)) x y} :=
                  fun x y ↦ @Fintype.ofFinite _ (hFinIdx x y).to_subtype
                let _ : ∀ x y : HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0)),
                    Fintype {q : StripModuli x y //
                      q ∈ outgoingEndIndexOneQuotient hQ T pStar s x y} :=
                  fun _ _ ↦ @Fintype.ofFinite _
                    (outgoingEndIndexOneQuotient_finite_of_ambient hQ T pStar s (bStar s)
                      (S.outSelect s (bStar s)) (hFinIdx _ _)).to_subtype
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (endIndex edge s 0))
                  G.vertexConstraint (EndSup (endIndex edge s 0)))
                let _ := Classical.decEq (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s))
                let dOut := weightedDifferential
                  (fun x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s) ↦ IsolatedStrip x y)
                  (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a)
                    s (WB).outgoingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
                let dOutIdx := weightedDifferential
                  (fun x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s) ↦
                    {q : StripModuli x y //
                      q ∈ indexOneQuotient (RemainingDart edge)
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                        (upperEmbedding edge hR s)
                        (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                        (S.outSelect s (bStar s)) x y})
                  (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a)
                    s (WB).outgoingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
                let dEndPaper := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                    (EndSup (endIndex edge s 0)) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ T pStar s q.val) :
                    JainFirst.Pairwise.K))
                let dEndPaperIdx := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                    (EndSup (endIndex edge s 0)) ↦
                    {q : StripModuli x y // q ∈ outgoingEndIndexOneQuotient hQ T pStar s x y})
                  (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ T pStar s q.val) :
                    JainFirst.Pairwise.K))
                let dEndNat := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                    (EndSup (endIndex edge s 0)) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (endIndex edge s 0)) (endIndex edge s 0) q.val) :
                    JainFirst.Pairwise.K))
                let dEndNatIdx := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                    (EndSup (endIndex edge s 0)) ↦
                    {q : StripModuli x y // q ∈ outgoingEndIndexOneQuotient hQ T pStar s x y})
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (endIndex edge s 0)) (endIndex edge s 0) q.val) :
                    JainFirst.Pairwise.K))
                (∀ v, chordRelabelEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                      (dEndPaper v) =
                    dOut (chordRelabelEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s)) v)) ∧
                  (∀ v, gaugedChordEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                        (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ T pStar s x))
                        (dEndNat v) =
                      dOut (gaugedChordEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                        (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ T pStar s x)) v)) ∧
                  dOut = dOutIdx ∧ dEndPaper = dEndPaperIdx ∧ dEndNat = dEndNatIdx) ∧
            -- (5) Unconditional incoming `IsolatedStrip` & `StageCounts.differential` triangular
            --     identification (`edge ∉ s`, incl. `s = ∅`, all 3 forms + zero entry + `= indexOne`)
            (∀ (s : Finset E) (he : edge ∉ s) (f : E → JainFirst.Pairwise.Kˣ),
              ∃ (hFinAnti : ∀ x y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s)), Finite (IsolatedStrip x y))
                (hFinTorus : ∀ x y : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s), Finite (IsolatedStrip x y))
                (hFinCross : ∀ (x : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s))
                  (y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s))),
                  Finite (IsolatedStrip
                    (incomingFullChord hQ T pStar s he (bStar s) 0 x)
                    (incomingFullChord hQ T pStar s he (bStar s) 1 y)))
                (hFinIdx : ∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s),
                  (indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.inSelect s he (bStar s)) i o).Finite),
                let e := incomingChordSumEquiv hQ T pStar s he (bStar s)
                let cAnti := falseEndStageCounts hQ pStar (insert edge s) hFinAnti
                let cTorus := falseEndStageCounts hQ pStar s hFinTorus
                have hFinIn : ∀ x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s), Finite (IsolatedStrip x y) := fun z w ↦ by
                  obtain ⟨sx, rfl⟩ := e.surjective z
                  obtain ⟨sy, rfl⟩ := e.surjective w
                  cases sx with
                  | inl x =>
                    cases sy with
                    | inl y =>
                      exact incoming_ambient_diag_isolated_finite hQ T pStar s (bStar s) he 1
                        hFinAnti x y
                    | inr y =>
                      have : IsEmpty (IsolatedStrip (e (Sum.inl x)) (e (Sum.inr y))) :=
                        incoming_anti_to_torus_isolated_isEmpty hQ T pStar s he (bStar s) x y
                      exact Finite.of_subsingleton
                  | inr x =>
                    cases sy with
                    | inl y => exact hFinCross x y
                    | inr y =>
                      exact incoming_ambient_diag_isolated_finite hQ T pStar s (bStar s) he 0
                        hFinTorus x y
                let _ : Fintype (HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s))) := cAnti.chords
                let _ : Fintype (HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s)) := cTorus.chords
                let _ : Fintype (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s)) := Fintype.ofEquiv _ e
                let _ : ∀ x y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s)),
                    Fintype (IsolatedStrip x y) := cAnti.rigid
                let _ : ∀ x y : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s), Fintype (IsolatedStrip x y) := cTorus.rigid
                let _ : ∀ x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s), Fintype (IsolatedStrip x y) :=
                  fun x y ↦ @Fintype.ofFinite _ (hFinIn x y)
                let _ : ∀ x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s),
                    Fintype {q : StripModuli x y //
                      q ∈ indexOneQuotient (RemainingDart edge)
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                        (upperEmbedding edge hR s)
                        (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                        (S.inSelect s he (bStar s)) x y} :=
                  fun x y ↦ @Fintype.ofFinite _ (hFinIdx x y).to_subtype
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (insert edge s, false))
                  G.vertexConstraint (edgeStage (insert edge s)))
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (s, false))
                  G.vertexConstraint (edgeStage s))
                let _ := Classical.decEq (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).incomingProfile) (L₁ s))
                let wCyl := fun {x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s)} (q : StripModuli x y) ↦
                  (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a)
                    s (WB).incomingProfile f q.polygonClass : JainFirst.Pairwise.K)
                let dIn := weightedDifferential
                  (fun x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s) ↦ IsolatedStrip x y)
                  (fun q ↦ wCyl q.val)
                let dInIdx := weightedDifferential
                  (fun x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s) ↦
                    {q : StripModuli x y //
                      q ∈ indexOneQuotient (RemainingDart edge)
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                        (upperEmbedding edge hR s)
                        (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                        (S.inSelect s he (bStar s)) x y})
                  (fun q ↦ wCyl q.val)
                let cross := crossBlockMap e
                  (fun x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s) ↦ IsolatedStrip x y)
                  (fun q ↦ wCyl q.val)
                let dAntiPaper := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s)) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ T pStar s he 1 q.val) :
                    JainFirst.Pairwise.K))
                let dTorusPaper := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ T pStar s he 0 q.val) :
                    JainFirst.Pairwise.K))
                let dAntiNat := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s)) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (insert edge s, false)) (insert edge s, false) q.val) :
                    JainFirst.Pairwise.K))
                let dTorusNat := weightedDifferential
                  (fun x y : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s) ↦ IsolatedStrip x y)
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (s, false)) (s, false) q.val) :
                    JainFirst.Pairwise.K))
                let ΦANat := unitScaleEquiv (fun x : HamiltonianChord
                    (Q.data pStar (insert edge s, false)) G.vertexConstraint
                    (edgeStage (insert edge s)) ↦
                  stripWeight f (incomingNativeTraceEndGauge hQ T pStar s he 1 x))
                let ΦTNat := unitScaleEquiv (fun x : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s) ↦
                  stripWeight f (incomingNativeTraceEndGauge hQ T pStar s he 0 x))
                let ΨNat := (ΦANat.prodCongr ΦTNat).trans (sumProdEquiv e)
                let crossNat := ΦANat.symm.toLinearMap.comp (cross.comp ΦTNat.toLinearMap)
                let ΦA := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingAntiGraphGauge hQ T pStar s he x))
                let ΦT := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingTorusGraphGauge hQ T pStar s he x))
                let Ψ := (ΦA.prodCongr ΦT).trans (sumProdEquiv e)
                let cross' := ΦA.symm.toLinearMap.comp (cross.comp ΦT.toLinearMap)
                (∀ pair, sumProdEquiv e (triangular dAntiPaper cross dTorusPaper pair) =
                    dIn (sumProdEquiv e pair)) ∧
                  (∀ pair, ΨNat (triangular dAntiNat crossNat dTorusNat pair) =
                    dIn (ΨNat pair)) ∧
                  (∀ pair, Ψ (triangular (cAnti.differential f) cross' (cTorus.differential f) pair) =
                    dIn (Ψ pair)) ∧
                  (∀ (x : HamiltonianChord (Q.data pStar (insert edge s, false))
                      G.vertexConstraint (edgeStage (insert edge s)))
                    (y : HamiltonianChord (Q.data pStar (s, false))
                      G.vertexConstraint (edgeStage s)),
                    weightedMatrix
                      (fun u v : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                        (L₀ (WB).incomingProfile) (L₁ s) ↦ IsolatedStrip u v)
                      (fun q ↦ wCyl q.val)
                      (e (Sum.inr y)) (e (Sum.inl x)) = 0) ∧
                  dIn = dInIdx) ∧
            -- (6) Exact `(A) = (B) = (C)` full index equality `levelIndex = EndRoundIndex`
            (∀ (s : Finset E),
              (∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0))} (w : Strip (Q.data pStar (endIndex edge s 0)) x y),
                levelIndex (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.outSelect s (bStar s))
                  (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w) =
                  outgoingEndRoundIndex hQ T pStar s w) ∧
              ∀ (he : edge ∉ s) (i : Fin 2)
                {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ)) G.vertexConstraint
                  (EndSup (endIndex edge s i.succ))}
                (w : Strip (Q.data pStar (endIndex edge s i.succ)) x y),
                levelIndex (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.inSelect s he (bStar s))
                  (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w) =
                  incomingEndRoundIndex hQ T pStar s he i w) ∧
            -- (7) Explicit non-vacuous pinned weighted diagonal Fredholm index splits at `δ`
            (∀ (s : Finset E),
              (∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0))} (w : Strip (Q.data pStar (endIndex edge s 0)) x y),
                ∃ (Fr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map)
                  (Kr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map))
                  (_ : ∀ q z, Fr.frame q z = ((z.1.1, (Kr.frame q (z.1.2, z.2)).1),
                      (Kr.frame q (z.1.2, z.2)).2))
                  (_ : ∀ q z, Fr.matrix q z = ((z.1.1, (Kr.matrix q (z.1.2, z.2)).1),
                      (Kr.matrix q (z.1.2, z.2)).2))
                  (Tb : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                      (upperEmbedding edge hR s)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map Fr.matrix)
                  (Tbc : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (movedLowerEmbedding G φ edge P₀)
                      (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map) Kr.matrix)
                  (h₀ : ∀ r, (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
                  (h₁ : ∀ r, (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordFinish) ∈ range (upperEmbedding edge hR s))
                  (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
                  (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordFinish) ∈
                      range (compactEndEmbedding edge hR hSmall (endIndex edge s 0)))
                  (C : CobordismFixedBoundarySpatialSectionData
                      (retainedData hQ T pStar s (bStar s)) Tb δ
                      (cobordismFixedBoundaryTracePlanes
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                        (upperEmbedding edge hR s)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map Fr.frame h₀ h₁))
                  (Dc : CobordismFixedBoundarySpatialSectionData
                      (endsCompactData edge (Q.data pStar) s 0) Tbc δ
                      (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
                        (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
                        (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                          (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map)
                        Kr.frame hc₀ hc₁)),
                  C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
                    C.linearization.index = Dc.linearization.index) ∧
              ∀ (he : edge ∉ s) (i : Fin 2)
                {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ)) G.vertexConstraint
                  (EndSup (endIndex edge s i.succ))}
                (w : Strip (Q.data pStar (endIndex edge s i.succ)) x y),
                ∃ (Fr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map)
                  (Kr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map))
                  (_ : ∀ q z, Fr.frame q z = ((z.1.1, (Kr.frame q (z.1.2, z.2)).1),
                      (Kr.frame q (z.1.2, z.2)).2))
                  (_ : ∀ q z, Fr.matrix q z = ((z.1.1, (Kr.matrix q (z.1.2, z.2)).1),
                      (Kr.matrix q (z.1.2, z.2)).2))
                  (Tb : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                      (upperEmbedding edge hR s)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map Fr.matrix)
                  (Tbc : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (movedLowerEmbedding G φ edge P₀)
                      (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map) Kr.matrix)
                  (h₀ : ∀ r, (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
                  (h₁ : ∀ r, (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordFinish) ∈ range (upperEmbedding edge hR s))
                  (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
                  (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordFinish) ∈
                      range (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ)))
                  (C : CobordismFixedBoundarySpatialSectionData
                      (retainedData hQ T pStar s (bStar s)) Tb δ
                      (cobordismFixedBoundaryTracePlanes
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                        (upperEmbedding edge hR s)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                        Fr.frame h₀ h₁))
                  (Dc : CobordismFixedBoundarySpatialSectionData
                      (endsCompactData edge (Q.data pStar) s i.succ) Tbc δ
                      (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
                        (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
                        (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                          (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map)
                        Kr.frame hc₀ hc₁)),
                  C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
                    C.linearization.index = Dc.linearization.index) := by
  classical
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiag, S, bStar, hbAllowed, hAllReg, hEI, hRF,
    hIdxFin, _, _, _, hFullIdx, _, hPinned⟩ :=
    selected_regular_endBlocks hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  have hIsoFin := fun s ↦ selectedStageIsolatedFinite_all hQ T S s (bStar s) (hAllReg s) (hRF s)
  refine ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiag, S, bStar, hbAllowed, hAllReg, hEI, hRF,
    ?_, ?_, hIsoFin, ?_, ?_, hFullIdx, hPinned⟩
  · intro s
    refine ⟨fun {_ _} q ↦ retainedData_outgoing_isolated_iff_indexOne hQ T pStar s (bStar s)
        (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 q,
      fun {_ _} q ↦ outgoingEnd_isolated_iff_endIndexOne hQ T pStar s (bStar s)
        (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 q,
      fun he ↦ ⟨fun {_ _} q ↦ retainedData_incoming_isolated_iff_indexOne hQ T pStar s (bStar s)
          (S.inSelect s he (bStar s)) (S.inLimit_le s he) ((hAllReg s).2 he) q,
        fun i {_ _} q ↦ incomingEnd_isolated_iff_endIndexOne hQ T pStar s he (bStar s) i
          (S.inSelect s he (bStar s)) (S.inLimit_le s he) ((hAllReg s).2 he) q⟩⟩
  · intro s
    refine ⟨fun x ↦ retainedData_outgoing_isolated_self_isEmpty hQ T pStar s (bStar s)
        (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 x,
      fun x ↦ outgoingEnd_isolated_self_isEmpty hQ T pStar s (bStar s)
        (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 x,
      fun he ↦ ⟨fun x ↦ retainedData_incoming_isolated_self_isEmpty hQ T pStar s he (bStar s)
          (S.inSelect s he (bStar s)) (S.inLimit_le s he) ((hAllReg s).2 he) x,
        fun i x ↦ incomingEnd_isolated_self_isEmpty hQ T pStar s he (bStar s) i
          (S.inSelect s he (bStar s)) (S.inLimit_le s he) ((hAllReg s).2 he) x,
        incoming_anti_to_torus_isEmpty hQ T pStar s he (bStar s)⟩⟩
  · intro s f
    refine ⟨(hIsoFin s).2.1, (hIdxFin s).1, ?_⟩
    have hOut := outgoing_isolated_block_identification hQ T pStar s (bStar s) f (hIsoFin s).2.1
    refine ⟨hOut.1, hOut.2, ?_, ?_, ?_⟩
    · apply LinearMap.ext; intro v; funext y
      simp only [weightedDifferential_apply]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * v x) ?_
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun q ↦
        retainedData_outgoing_isolated_iff_indexOne hQ T pStar s (bStar s)
          (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 q)
        (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
    · apply LinearMap.ext; intro v; funext y
      simp only [weightedDifferential_apply]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * v x) ?_
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun q ↦
        outgoingEnd_isolated_iff_endIndexOne hQ T pStar s (bStar s)
          (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 q)
        (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
    · apply LinearMap.ext; intro v; funext y
      simp only [weightedDifferential_apply]
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * v x) ?_
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun q ↦
        outgoingEnd_isolated_iff_endIndexOne hQ T pStar s (bStar s)
          (S.outSelect s (bStar s)) (S.outLimit_le s) (hAllReg s).1 q)
        (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
  · intro s he f
    have hFinAnti : ∀ x y : HamiltonianChord (Q.data pStar (insert edge s, false))
        G.vertexConstraint (edgeStage (insert edge s)), Finite (IsolatedStrip x y) :=
      ((hIsoFin s).2.2 he).2 1
    have hFinTorus : ∀ x y : HamiltonianChord (Q.data pStar (s, false))
        G.vertexConstraint (edgeStage s), Finite (IsolatedStrip x y) :=
      ((hIsoFin s).2.2 he).2 0
    have hFinCross : ∀ (x : HamiltonianChord (Q.data pStar (s, false))
          G.vertexConstraint (edgeStage s))
        (y : HamiltonianChord (Q.data pStar (insert edge s, false))
          G.vertexConstraint (edgeStage (insert edge s))),
        Finite (IsolatedStrip
          (incomingFullChord hQ T pStar s he (bStar s) 0 x)
          (incomingFullChord hQ T pStar s he (bStar s) 1 y)) :=
      fun x y ↦ ((hIsoFin s).2.2 he).1 _ _
    refine ⟨hFinAnti, hFinTorus, hFinCross, ((hIdxFin s).2.2 he).1, ?_⟩
    have hIn := incoming_isolated_triangular_stageCounts hQ T pStar s (bStar s) he f
      hFinAnti hFinTorus hFinCross
    refine ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, ?_⟩
    apply LinearMap.ext; intro v; funext y
    simp only [weightedDifferential_apply]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * v x) ?_
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun q ↦
      retainedData_incoming_isolated_iff_indexOne hQ T pStar s (bStar s)
        (S.inSelect s he (bStar s)) (S.inLimit_le s he) ((hAllReg s).2 he) q)
      (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)

end SelectedIsolatedEndBlocks

end JainFirst.Unconditional.CylindricalEndBlocks
