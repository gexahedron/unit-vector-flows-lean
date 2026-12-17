module

public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.NativeStripShiftMass
import all JainFirst.NativeInterface.V2.Analysis

/-!
# The two bounds on the total index of a retained chain

Manuscript §3.1: "A Maslov-two bubble would leave an index-zero strip. Regularity excludes a nonconstant such strip,
since translation would give a nonzero kernel in Fredholm index zero; a constant strip cannot join generators in
different end fibres." In the form of the route of record, for one retained matched chain:

* `levelIndex_nonneg_of_regular`, `levelIndex_pos_of_regular_nonstationary`: a regular level has nonnegative full
  index, and positive full index when it is nonstationary (its physical translation jet is a nonzero element of the
  kernel of the same weighted derivative).
* **`chainIndex_pos_of_levels`** (action `cross-block-bubbles--positive-residual-chain-index`): a matched chain
  joining two distinct exterior chords, every level of which is regular at one weight, has positive total full
  index. `chainIndex_pos` is the same when every actual strip is regular.
* `energy_eq_of_levelIndex_eq`, `levelIndex_eq_of_energy_eq`, `levelIndex_longitudinalShift`: under the
  energy–index identity, same-ended actual strips have equal energy exactly when they have equal full index; in
  particular a longitudinal translate of a strip has the full index of the strip, so translates of a
  full-index-two sequence are full-index-two sequences.
* **`chainIndex_nonpos_of_budget`**, **`exists_chain_index_nonpos_of_concentration`** (action
  `cross-block-bubbles--residual-chain-index`): the energy–index identity and the `+2π` mass budget of a
  full-index-two sequence whose energy concentrates give a matched chain of nonpositive total full index.

The hypotheses `AllStripsRegular`, `RelativeChainEnergyIndex` and `ProfileBubbleMass` are the conclusions of open
blueprint actions; they are not proved here.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Manifold Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance crossBlockTotalIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁}

local notation "m[" u "]" => levelIndex D j₀ j₁ hRange₀ hRange₁ selection u
local notation "Σm[" c "]" => chainIndex D j₀ j₁ hRange₀ hRange₁ selection c

/-! ### Regular levels -/

/-- A regular actual strip has nonnegative full index: its onto Fredholm derivative has index the dimension of its
kernel, and the certificate identifies that index with the reference index. -/
theorem levelIndex_nonneg_of_regular {δ : ℝ} (u : Strip A input output)
    (h : LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) : 0 ≤ m[u] := by
  obtain ⟨C, hC, hOnto⟩ := h
  have hIndex := C.linearization.index_of_surjective hOnto
  rw [hC.index_eq_reference] at hIndex
  change 0 ≤ (family D j₀ j₁ hRange₀ hRange₁ selection u).reference.linearization.index
  rw [hIndex]
  exact Int.natCast_nonneg _

/-- A regular nonstationary actual strip has positive full index: the physical translation jet is a nonzero element
of the kernel of the same weighted derivative. -/
theorem levelIndex_pos_of_regular_nonstationary {δ : ℝ} (u : Strip A input output)
    (h : LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) (hn : u.Nonstationary) : 0 < m[u] := by
  obtain ⟨C, hC, hOnto⟩ := h
  obtain ⟨orbit, slice, -, hNe, -, hReal, -⟩ := hC.physicalSlice hn
  have hKer : C.linearization orbit = 0 := hReal.2.1
  let _ : FiniteDimensional ℝ C.linearization.ker := hC.fredholm.finite_ker
  let v : C.linearization.ker := ⟨orbit, hKer⟩
  have hv : v ≠ 0 := fun hzero ↦ hNe (congrArg Subtype.val hzero)
  have hk : 0 < finrank ℝ C.linearization.ker :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := C.linearization.ker)).2 ⟨v, hv⟩
  have hIndex := C.linearization.index_of_surjective hOnto
  rw [hC.index_eq_reference] at hIndex
  change 0 < (family D j₀ j₁ hRange₀ hRange₁ selection u).reference.linearization.index
  rw [hIndex]
  exact_mod_cast hk

/-! ### The positive bound -/

/-- **Translation makes the residual chain index positive.** A matched chain joining two distinct exterior chords,
every level of which is regular at the weight `δ`, has positive total full index. Stationary levels are kept and
contribute nonnegative indices; the nonstationary level forced by the distinct ends contributes a positive one. -/
theorem chainIndex_pos_of_levels {δ : ℝ} (hEnds : input ≠ output) (c : MatchedChain A L₀ L₁ input output)
    (hReg : ∀ i, LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ (c.level i)) : 0 < Σm[c] := by
  obtain ⟨i, hi⟩ := c.exists_nonstationary hEnds
  exact Finset.sum_pos' (fun k _ ↦ levelIndex_nonneg_of_regular D j₀ j₁ hRange₀ hRange₁ selection (c.level k) (hReg k))
    ⟨i, Finset.mem_univ i,
      levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection (c.level i) (hReg i) hi⟩

/-- The same when every actual strip is regular at one positive weight of the window. -/
theorem chainIndex_pos {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hEnds : input ≠ output) (c : MatchedChain A L₀ L₁ input output) : 0 < Σm[c] :=
  chainIndex_pos_of_levels D j₀ j₁ hRange₀ hRange₁ selection hEnds c fun i ↦ hReg.2.2 (c.level i)

/-! ### The nonpositive bound -/

/-- The total index of a chain of one level is the index of that level. -/
theorem chainIndex_single (u : Strip A input output) : Σm[MatchedChain.single u] = m[u] := by
  change ∑ _i : Fin (0 + 1), m[u] = m[u]
  simp

/-- The energy–index identity makes the energy of two actual strips with the same exterior chords and the same full
index equal. No energy bound is assumed. -/
theorem energy_eq_of_levelIndex_eq (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u v : Strip A input output) (h : m[u] = m[v]) : u.energy = v.energy := by
  have hId := hEI u (MatchedChain.single v)
  rw [MatchedChain.single_energy, chainIndex_single, h, sub_self, Int.cast_zero, mul_zero] at hId
  exact sub_eq_zero.mp hId

/-- Conversely, the energy–index identity gives two actual strips with the same exterior chords and the same
energy the same full index. -/
theorem levelIndex_eq_of_energy_eq (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u v : Strip A input output) (h : u.energy = v.energy) : m[u] = m[v] := by
  have hId := hEI u (MatchedChain.single v)
  rw [MatchedChain.single_energy, chainIndex_single, h, sub_self] at hId
  have hZero : ((m[u] - m[v] : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hId.symm).resolve_left Real.pi_pos.ne'
  have hInt : m[u] - m[v] = 0 := by exact_mod_cast hZero
  omega

/-- Under the energy–index identity, a longitudinal translate of an actual strip has the same full index as the
strip. The selection chooses the section family strip by strip, so this is not automatic. -/
theorem levelIndex_longitudinalShift (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u : Strip A input output) (a : ℝ) : m[u.longitudinalShift a] = m[u] :=
  levelIndex_eq_of_energy_eq D j₀ j₁ hRange₀ hRange₁ selection hEI _ _ (u.longitudinalShift_energy a)

/-- **The scalar step.** For an actual full-index-two strip and a matched chain with the same exterior chords, the
energy–index identity and the budget `E(c) + 2π ≤ E(u)` force the total full index of the chain to be nonpositive. -/
theorem chainIndex_nonpos_of_budget (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u : Strip A input output) (hTwo : m[u] = 2) (c : MatchedChain A L₀ L₁ input output)
    (hBudget : c.energy + 2 * Real.pi ≤ u.energy) : Σm[c] ≤ 0 := by
  have hId := hEI u c
  rw [hTwo] at hId
  have hπ := Real.pi_pos
  have hReal : ((2 - Σm[c] : ℤ) : ℝ) ≥ 2 := by
    by_contra hlt
    have hlt' : ((2 - Σm[c] : ℤ) : ℝ) < 2 := lt_of_not_ge hlt
    have := mul_lt_mul_of_pos_left hlt' hπ
    linarith
  have hInt : (2 : ℤ) ≤ 2 - Σm[c] := by exact_mod_cast hReal
  omega

/-- **Bubbling makes the residual chain index nonpositive.** A sequence of actual full-index-two strips with fixed
exterior chords whose energy concentrates at a source point has a matched chain with the same exterior chords,
within the `+2π` budget of the first strip, whose total full index is nonpositive. -/
theorem exists_chain_index_nonpos_of_concentration
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (u : ℕ → Strip A input output) (hTwo : ∀ n, m[u n] = 2) (hConc : Concentrates D u) :
    ∃ c : MatchedChain A L₀ L₁ input output, c.energy + 2 * Real.pi ≤ (u 0).energy ∧ Σm[c] ≤ 0 := by
  obtain ⟨c, hc⟩ := hMass u hTwo hConc
  exact ⟨c, hc, chainIndex_nonpos_of_budget D j₀ j₁ hRange₀ hRange₁ selection hEI (u 0) (hTwo 0) c hc⟩

end JainFirst.Unconditional.CrossBlock
