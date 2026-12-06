module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import JainFirst.Floer.Disc
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Disc
import all Mathlib.Basic.Complex.Basic

/-!
# Actual marked-disc insertion in the original Hamiltonian strip datum

The attached disc and its mark are fixed before the scale. The same original
Hamiltonian flow, anchored at the attached edge, transports the explicit
cutoff insertion to the physical strip. It retains both boundary labels and
the entire original chord outside a compact insertion region. This is a
trial map; the Floer equation, residual bound and nonlinear correction are
separate obligations.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The boundary label on the chosen side. -/
def sideBrane {M : Type} (L₀ L₁ : Set M) (upper : Bool) : Set M :=
  if upper then L₁ else L₀

/-- The actual transverse time of the attached boundary. -/
def sideTime (upper : Bool) : ℝ := if upper then 1 else 0

/-- The actual endpoint of the original full chord. -/
def sideEndpoint (upper : Bool) : ChordInterval :=
  if upper then chordFinish else chordStart

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- A supplied original disc attached to the original chord at its own mark.
No preglue or new geometric map is assumed by this data. -/
structure AttachedDisc (x : HamiltonianChord A L₀ L₁) (upper : Bool) where
  disc : Disc I (sideBrane L₀ L₁ upper)
  mark : discBoundary
  at_node : disc mark = x.val (sideEndpoint upper)

/-- Insert the same marked disc in its original boundary coordinate. -/
def markedDiscMap (d : AttachedDisc x upper) (node ε : ℝ) (p : ℝ × ℝ) : M :=
  d.disc ((d.mark : ℂ) * discCoordinate upper node ε p)

/-- The physical trial map in the original datum, with the original flow
anchored at the boundary where the disc is attached. -/
def physicalMap (d : AttachedDisc x upper) (node ε : ℝ) (p : ℝ × ℝ) : M :=
  chordFlow A (sideTime upper) p.2 (markedDiscMap d node ε p)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem markedDiscMap_smooth (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (markedDiscMap d node ε) closedStrip := by
  have hm : ‖(d.mark : ℂ)‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using d.mark.property
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (d.mark : ℂ) * discCoordinate upper node ε p) closedStrip :=
    contDiffOn_const.mul (discCoordinate_contDiffOn upper node hε)
  exact d.disc.smooth.comp hc.contMDiffOn (by
    intro p hp
    change (d.mark : ℂ) * discCoordinate upper node ε p ∈ closedDisc
    rw [closedDisc, mem_closedBall_zero_iff, norm_mul, hm, one_mul]
    exact discCoordinate_norm_le_one upper node hε hp)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem markedDiscMap_attached_boundary (d : AttachedDisc x upper) (node s : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    markedDiscMap d node ε (s, sideTime upper) ∈ sideBrane L₀ L₁ upper := by
  apply d.disc.boundary
  change (d.mark : ℂ) * discCoordinate upper node ε (s, sideTime upper) ∈ discBoundary
  rw [discBoundary, mem_sphere_zero_iff_norm, norm_mul,
    show ‖(d.mark : ℂ)‖ = 1 by simpa only [discBoundary, mem_sphere_zero_iff_norm] using d.mark.property]
  simpa only [sideTime, one_mul] using discCoordinate_attach_norm upper node s hε

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem markedDiscMap_opposite_boundary (d : AttachedDisc x upper) (node ε s : ℝ) :
    markedDiscMap d node ε (s, if upper then 0 else 1) = x.val (sideEndpoint upper) := by
  unfold markedDiscMap
  rw [discCoordinate_opposite_edge, mul_one]
  exact d.at_node

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem markedDiscMap_eq_node_of_far (d : AttachedDisc x upper) (node ε : ℝ)
    {p : ℝ × ℝ} (hp : 1 / 4 ≤ |p.1 - node|) :
    markedDiscMap d node ε p = x.val (sideEndpoint upper) := by
  unfold markedDiscMap
  rw [discCoordinate_eq_one_of_far upper node ε hp, mul_one]
  exact d.at_node

/-- The actual full chord is the same flow from either of its endpoints. -/
theorem chordFlow_from_side (A : StripData form) (hω : form.IsNondegenerate)
    {L₀ L₁ : Set M} (x : HamiltonianChord A L₀ L₁) (upper : Bool) (t : ChordInterval) :
    chordFlow A (sideTime upper) t.val (x.val (sideEndpoint upper)) = x.val t := by
  cases upper
  · exact chord_eq_flow A hω x t
  · change chordFlow A 1 t.val (x.val chordFinish) = x.val t
    rw [← chord_eq_flow A hω x chordFinish, chordFlow_trans A hω]
    exact chord_eq_flow A hω x t

/-- Smoothness includes both physical strip boundaries. -/
theorem physicalMap_smooth (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (physicalMap d node ε) closedStrip := by
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  exact (chordFlow_contMDiff A hω).comp_contMDiffOn
    (((contMDiff_const (c := sideTime upper)).prodMk ht).contMDiffOn.prodMk
      (markedDiscMap_smooth d node hε))

/-- The whole original chord path, with no endpoint truncation or new chord,
is retained outside the fixed insertion region. -/
theorem physicalMap_eq_chord_of_far (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hfar : 1 / 4 ≤ |p.1 - node|) :
    physicalMap d node ε p = x.val (chordParameter p.2) := by
  unfold physicalMap
  rw [markedDiscMap_eq_node_of_far d node ε hfar]
  simpa only [projIcc_of_mem zero_le_one hp] using
    chordFlow_from_side A hω x upper (⟨p.2, hp⟩ : ChordInterval)

/-- Both boundary labels belong to the same original strip datum. -/
theorem physicalMap_boundary (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    physicalMap d node ε (s, 0) ∈ L₀ ∧ physicalMap d node ε (s, 1) ∈ L₁ := by
  cases upper
  · constructor
    · simpa only [physicalMap, sideTime, Bool.false_eq_true, ↓reduceIte, chordFlow_self,
        sideBrane] using markedDiscMap_attached_boundary d node s hε
    · have h := markedDiscMap_opposite_boundary d node ε s
      change markedDiscMap d node ε (s, 1) = x.val chordStart at h
      change chordFlow A 0 1 (markedDiscMap d node ε (s, 1)) ∈ L₁
      rw [h, chord_eq_flow A hω x chordFinish]
      exact x.property.2.1
  · constructor
    · have h := markedDiscMap_opposite_boundary d node ε s
      change markedDiscMap d node ε (s, 0) = x.val chordFinish at h
      change chordFlow A 1 0 (markedDiscMap d node ε (s, 0)) ∈ L₀
      rw [h]
      have he := chordFlow_from_side A hω x true chordStart
      change chordFlow A 1 0 (x.val chordFinish) = x.val chordStart at he
      rw [he]
      exact x.property.1
    · simpa only [physicalMap, sideTime, ↓reduceIte, chordFlow_self, sideBrane] using
        markedDiscMap_attached_boundary d node s hε

/-- The original inverse chord flow reads back exactly the inserted original
disc map; no separately selected frame is used. -/
theorem physicalMap_reverseFlow (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node ε : ℝ) (p : ℝ × ℝ) :
    chordFlow A p.2 (sideTime upper) (physicalMap d node ε p) = markedDiscMap d node ε p := by
  unfold physicalMap
  rw [chordFlow_trans A hω, chordFlow_self]

/-- Exact recovery of the same original marked disc on the scaled core. -/
theorem physicalMap_rescaled_core (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    chordFlow A (rescaledPoint upper node ε z).2 (sideTime upper)
      (physicalMap d node ε (rescaledPoint upper node ε z)) =
        d.disc ((d.mark : ℂ) * standardCayley z) := by
  rw [physicalMap_reverseFlow hω]
  unfold markedDiscMap
  rw [discCoordinate_rescaled_core upper node hε z hcore]

end JainFirst.NativeDiscFacePreglue
