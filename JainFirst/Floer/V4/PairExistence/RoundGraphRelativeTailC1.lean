module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.SliceBlockGeometry

/-!
# Common graph-height C¹ decay with relative chord data

The actual height Hamiltonian is fixed. The selected compatible time family
may vary away from the open neighbourhoods of its actual finite chord graphs.
-/

public noncomputable section

open Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
variable (pair : Option V2.Label → Option V2.Label →
  StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦
  HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
local notation "n" X => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
local notation "W" X => BoundaryCoordinates (n X)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- Keeping the entire chord Hamiltonian retains the same native chord carrier. -/
private theorem hamiltonianChord_eq_of_same_hamiltonian (P Q : StripData F)
    (h : P.hamiltonian = Q.hamiltonian) (L₀ L₁ : Set Mₛ) :
    HamiltonianChord (I := Iₛ) P L₀ L₁ = HamiltonianChord (I := Iₛ) Q L₀ L₁ := by
  cases P
  cases Q
  cases h
  rfl

/-- The actual finite chord bases are independent of the compatible structure
chosen with the fixed height Hamiltonian. -/
@[instance_reducible] def roundGraphRelativePairGenerators
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Option V2.Label) : Fintype (C X Y) := by
  change Fintype (HamiltonianChord (pair X Y) (L X) (L Y))
  rw [hamiltonianChord_eq_of_same_hamiltonian _ _ (hH X Y)]
  exact roundGraphHeightPairGenerators G φ X Y

/-- Matching the actual Hamiltonian retains the same flow and height field. -/
private theorem roundGraphRelativePair_vectorField
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Option V2.Label) :
    chordVectorField (I := Iₛ) (pair X Y) =
      fun _ ↦ (F).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
  calc
    _ = chordVectorField (roundGraphHeightPairData G φ X Y) := by
      funext t x
      unfold chordVectorField
      rw [hH X Y]
    _ = _ := roundGraphHeightPairData_vectorField G φ X Y

/-- Nondegeneracy is the actual smooth endpoint condition for the same height
Hamiltonian, without a restriction on the interior choice of compatible J. -/
private theorem roundGraphRelativePair_nativeNondegenerate
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Option V2.Label) :
    NativeInterface.V2.NondegeneratePair
      (I₀ := (NativeInterface.V2.graphBranes G φ (V2.decoration X)).model)
      (I₁ := (NativeInterface.V2.graphBranes G φ (V2.decoration Y)).model)
      (pair X Y) (hσ).isNondegenerate
      (NativeInterface.V2.graphBranes G φ (V2.decoration X)).embedding
      (NativeInterface.V2.graphBranes G φ (V2.decoration Y)).embedding
      (chordFlow (I := Iₛ) (pair X Y) 0) := by
  have hX := graphBranes_half_dimension G φ (V2.decoration X)
  have hY := graphBranes_half_dimension G φ (V2.decoration Y)
  refine nondegeneratePair_chordFlow _ _ _ _
    (graphLagrangianObligation G φ (V2.decoration X))
    (graphLagrangianObligation G φ (V2.decoration Y)) (by omega) ?_
  apply (graphBranes_nondegenerate_iff G φ _ _ _).2
  have hflow : chordFlow (pair X Y) = chordFlow (roundGraphHeightPairData G φ X Y) := by
    funext s t x
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have href := roundGraphHeightPairData_nondegenerate G φ X Y
  unfold NondegenerateChordEndpoints chordEndpointPairs chordEndpointDifference at href ⊢
  rwa [hflow]

/-- The round complex structure is required only on open neighbourhoods of the
actual chord graphs in the time–target product. -/
def RoundGraphChordGraphNeighborhoods : Prop :=
  ∀ (X Y : Option V2.Label) (g : C X Y), ∃ U : Set (ℝ × Mₛ), IsOpen U ∧
    (∀ t ∈ T, (t, g.val (chordParameter t)) ∈ U) ∧
    ∀ p ∈ U, (pair X Y).complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2

/-- At each actual chord, the end chart and the open interval of C¹ rates work
for every strip incident at that end. -/
theorem exists_roundGraphRelativePair_commonEndC1
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) (X Y : Option V2.Label)
    (g : C X Y) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (other : C X Y)
          (u : Strip (pair X Y) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let P := pair X Y
  let A := V2.decoration X
  let B := V2.decoration Y
  let hnd := (decorated_nativeNondegenerate_iff G φ P A B).1
    (roundGraphRelativePair_nativeNondegenerate G φ pair hH X Y)
  have hA : range (j X) = L X := range_decoratedBraneParam G φ A
  have hB : range (j Y) = L Y := range_decoratedBraneParam G φ B
  have hdim : (n X) = (n Y) := by
    have hx := decoratedBraneParam_half_dimension G φ A
    have hy := decoratedBraneParam_half_dimension G φ B
    change 2 * (n X) = _ at hx
    change 2 * (n Y) = _ at hy
    omega
  obtain ⟨U, hU, hg, hJ⟩ := hRound X Y g
  let hfield := roundGraphRelativePair_vectorField G φ pair hH X Y
  let hcomp := Native.Slice.Block.productStructure_compatible (Dart E)
  cases out
  · have hc := exists_chordFlow_commonInputTailC1 P hσ hcomp hnd
    rw [hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g (fun other u ↦
      chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y) hfield u false hU
        (by simpa only [Bool.false_eq_true, ite_false] using hg) hJ)
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonneg hnon] using hs s' ht
  · have hc := exists_chordFlow_commonOutputTailC1 P hσ hcomp hnd
    rw [← hdim, hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g (fun other u ↦
      chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y) hfield u true hU
        (by simpa only [ite_true] using hg) hJ)
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_le_atBot (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs s' ht

/-- One common open C¹ rate interval applies to every end on the selected finite
actual chord bases. -/
theorem exists_roundGraphRelativePair_uniform_C1
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label) (g : C X Y) (out : Bool),
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ∀ (other : C X Y)
          (u : Strip (pair X Y) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  classical
  choose ψ hsource hzero γ hγ hc1 using exists_roundGraphRelativePair_commonEndC1 G φ pair hH hRound
  let : ∀ X Y : Option V2.Label, Fintype (C X Y) := roundGraphRelativePairGenerators G φ pair hH
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, (C X Y) × Bool
  let : Fintype Q := inferInstance
  let α : Q → ℝ := fun q ↦ γ q.1 q.2.1 q.2.2.1 q.2.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · refine ⟨Finset.univ.inf' h α, (Finset.lt_inf'_iff h).2
      (fun q _ ↦ hγ q.1 q.2.1 q.2.2.1 q.2.2.2), ?_⟩
    intro X Y g out
    refine ⟨ψ X Y g out, hsource X Y g out, hzero X Y g out, fun other u rate hr hrate ↦ ?_⟩
    exact hc1 X Y g out other u rate hr (hrate.trans_le
      (Finset.inf'_le α (Finset.mem_univ (⟨X, Y, g, out⟩ : Q))))
  · refine ⟨1, one_pos, fun X Y g out ↦ (h ⟨⟨X, Y, g, out⟩, Finset.mem_univ _⟩).elim⟩

end JainFirst.Floer.V4
