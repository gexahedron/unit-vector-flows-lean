module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightDecayAcceptance
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.Floer.V4.PairExistence.ChordAutonomousTailJets
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Actual all-orders graph-height decay with relative structures

Each end uses the round structure on a neighbourhood of its actual chord
as a local hypothesis. The reference Hamiltonian, strip carrier and
moving frame are exactly those of the selected data.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

variable (pair : Option V2.Label → Option V2.Label →
  StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦
  HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
local notation "Iᴸ" X => V5.braneModel V E (V2.decoration X)
local notation "n" X => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
local notation "Wₑ" X => BoundaryCoordinates (n X)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- All actual strips of the relative graph family satisfy native all-orders
chord asymptotics at both ends, throughout one common rate interval. -/
theorem exists_roundGraphRelativePair_uniformChordAsymptotics
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label) (input output : C X Y)
      (u : Strip (pair X Y) input output) (rate : ℝ),
      0 < rate → rate < γ → NativeInterface.ExponentialChordAsymptotics (pair X Y) u rate := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  refine ⟨γ, hγ, fun X Y input output u rate hr hrg ↦ ?_⟩
  let P := pair X Y
  let j₁' := chordFlow P 1 0 ∘ (j Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ P (V2.decoration X) (V2.decoration Y)).1
    (roundGraphRelativePair_nativeNondegenerate G φ pair hH X Y)
  have hj₀ : (hσ).isNondegenerate.IsLagrangianEmbedding (Iᴸ X) (j X) := hnd.1
  have hj₁ : (hσ).isNondegenerate.IsLagrangianEmbedding (Iᴸ Y) j₁' :=
    chordFlowReverse_lagrangianEmbedding P hσ hnd.2.1 1
  have h₀ : range (j X) = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have h₁ : range (j Y) = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  have hj₁' : range j₁' = chordFlow P 0 1 ⁻¹' L Y := by
    rw [chordFlowReverse_range P hσ, h₁]
  let u' := chordFlowStraightenedStrip hσ u
  have hlow (s : ℝ) : (v u) (s, 0) ∈ range (j X) := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hupp (s : ℝ) : (v u) (s, 1) ∈ range j₁' := by
    rw [hj₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  apply exponentialChordAsymptotics_of_chordFlow_coordinates (W := Wₑ X) hσ u rate hr
  intro out
  let g : C X Y := if out then output else input
  obtain ⟨U, hU, hg, hJ⟩ := hRound X Y g
  have hcr := chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y)
    (roundGraphRelativePair_vectorField G φ pair hH X Y) u out hU hg hJ
  obtain ⟨ψ, hx, hz, hdec⟩ := hC1 X Y g out
  have hnear : ∃ B > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    cases out
    · exact hdec output u rate hr hrg
    · exact hdec input u rate hr hrg
  obtain ⟨B, hB, hnear⟩ := hnear
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (j X) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow P 1 0 ((j Y) b) = _
    rw [hb, ← chord_eq_flow P (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  refine ⟨ψ, hx, hz, fun k ↦ ?_⟩
  obtain ⟨Mₖ, hMₖ, hjet⟩ := exists_autonomous_tail_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible (Dart E)).tames hj₀ hj₁ ha hjb hx hz hus out hlim hcr
    hlow hupp hr hB.le (hnear.mono fun _ hs t ht ↦ (hs t ht).2) k
  obtain ⟨R, hR, hjet'⟩ := tail_eventually_exists out hjet
  exact ⟨Mₖ, R, hMₖ, hR, fun s t ht hs ↦ hjet' s (by cases out <;> exact hs) t ht⟩

local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

private theorem exists_roundGraphRelative_endSpectral
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Option V2.Label) (g : C X Y) :
    ∃ gap, NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
      (chordFlow (pair X Y) 0) g gap :=
  exists_endSpectralRealization_chordFlow (pair X Y)
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (B X) (B Y)
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration X))
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration Y))
    (roundGraphRelativePair_nativeNondegenerate G φ pair hH X Y) g

/-- A single positive weight and actual end gaps give literal native chord decay
for every strip of the selected graph height family. -/
theorem exists_roundGraphRelativePair_chordDecayAcceptance
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ X Y : Option V2.Label, C X Y → ℝ,
      (∀ X Y (g : C X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
        NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
          (chordFlow (pair X Y) 0) g (gap X Y g)) ∧
      ∀ X Y (input output : C X Y),
        NativeInterface.V2.ChordDecayAcceptance (pair X Y) input output δ
          (min (gap X Y input) (gap X Y output)) := by
  classical
  obtain ⟨γ, hγ, hdec⟩ := exists_roundGraphRelativePair_uniformChordAsymptotics G φ pair hH hRound
  choose q hq using exists_roundGraphRelative_endSpectral G φ pair hH
  let gap (X Y : Option V2.Label) (g : C X Y) := min (q X Y g) γ
  have hreal X Y (g : C X Y) : 0 < gap X Y g ∧
      NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
        (chordFlow (pair X Y) 0) g (gap X Y g) := by
    obtain ⟨h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, h₅⟩ := hq X Y g
    have hpos : 0 < gap X Y g := lt_min h₅.1 hγ
    refine ⟨hpos, h₀, frame, J, L₀, L₁, h₁, h₂, h₃, h₄, hpos, ?_⟩
    intro a ha hL₀ hL₁
    refine (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc
      (fun t _ ↦ sq_nonneg ‖a t‖))).trans (h₅.2 a ha hL₀ hL₁)
    exact pow_le_pow_left₀ hpos.le (min_le_left _ _) 2
  let : ∀ X Y : Option V2.Label, Fintype (C X Y) := roundGraphRelativePairGenerators G φ pair hH
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, C X Y
  let : Fintype Q := inferInstance
  let rates (w : Q) := gap w.1 w.2.1 w.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · let m := Finset.univ.inf' h rates
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun w _ ↦ (hreal w.1 w.2.1 w.2.2).1
    have hb X Y (g : C X Y) : m / 2 < gap X Y g :=
      (half_lt_self hm).trans_le (Finset.inf'_le rates (Finset.mem_univ (⟨X, Y, g⟩ : Q)))
    refine ⟨m / 2, half_pos hm, gap, (fun X Y g ↦ ⟨⟨half_pos hm, hb X Y g⟩, (hreal X Y g).2⟩), ?_⟩
    intro X Y i o
    refine ⟨⟨half_pos hm, lt_min (hb X Y i) (hb X Y o)⟩, fun rate hlo hhi u ↦ ?_⟩
    apply hdec X Y i o u rate ((half_pos hm).trans hlo)
    exact hhi.trans_le ((min_le_left _ _).trans (min_le_right (q X Y i) γ))
  · refine ⟨1, one_pos, gap, (fun X Y g ↦ (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim), ?_⟩
    exact fun X Y g ↦ (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Floer.V4
