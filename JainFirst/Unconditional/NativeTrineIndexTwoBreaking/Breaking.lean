module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Isolation
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergence
public import JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.StripTopologyCore

/-!
# Breaking into the original retained profile strips

The output below is indexed by the caller's exact subsequence, centres
and filled profiles. Its matched levels are those very maps, with only
endpoint casts. Their full native indices use the unchanged retained
weight, and the original translations give all-order convergence on
both closed strip sides. No further subsequence or extraction is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeTrineCompactnessSelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {heightCap externalCap : ℝ}
  (K : RetainedSelection G φ axes ε hε hπ heightCap externalCap)

/-- A breaking whose length is fixed before the record is constructed.
Each level has the original filled profile map, energy and integral class.
The full convergence clause names the original centres `c` explicitly.
The certified native indices are those of the same retained local system
on the original profiles, and all operators remain at `K.weight`. -/
structure SelectedBreaking
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ) where
  chord : Fin (N + 1) → HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators
  output_eq : chord 0 = output
  input_eq : chord (Fin.last N) = input
  profile_input : ∀ i : Fin N, chord i.succ = (p i).input
  profile_output : ∀ i : Fin N, chord i.castSucc = (p i).output
  level : ∀ i : Fin N, Strip (K.family.data K.parameter) (chord i.succ) (chord i.castSucc)
  nonstationary : ∀ i, (level i).Nonstationary
  original_map : ∀ i, (level i).map = (p i).strip.map
  original_energy : ∀ i, (level i).energy = (p i).strip.energy
  original_class : ∀ i, (level i).polygonClass = (p i).strip.polygonClass
  transport : ∀ i, StripProductTransport (trineSpatialIndexedMap (level i).map)
  certified : ∀ i j, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap (level i).map) j) ((transport i).coords j).matrix
  actualIndex : ∀ i, TrineSpatialSectionHasIndex (level i) (transport i)
    K.weight (K.localSystem.index (p i).strip)
  one_index : N = 1 → ∀ i, K.localSystem.index (p i).strip = 2
  two_index : N = 2 → ∀ i, K.localSystem.index (p i).strip = 1
  isolated : N = 2 → ∀ i,
    IsOpen ({(stripPoint (K.family.data K.parameter) (chord i.succ) (chord i.castSucc)
      ⟨level i, nonstationary i⟩)} : Set (Floer.StripModuli (chord i.succ) (chord i.castSucc)))
  strictMono : StrictMono σ
  length_pos : 0 < N
  length_le_two : N ≤ 2
  separated : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop
  smooth_at_centres : ∀ i,
    let f := fun n (z : ℝ × ℝ) ↦ stripMap (u (σ n)).map (z.1 + c i n, z.2)
    let g := stripMap (level i).map
    TendstoLocallyUniformlyOn f g atTop Floer.closedStrip ∧
      ∀ x (s : Set (ℝ × ℝ)), IsCompact s →
        s ⊆ Floer.closedStrip ∩ g ⁻¹' (extChartAt I₃ x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ f n) Floer.closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ g) Floer.closedStrip) atTop s
  source_energy : ∀ n, (u n).energy = (u 0).energy
  energy_sum : (∑ i, (level i).energy) = (u 0).energy
  class_conservation : ∀ᶠ n in atTop,
    (u (σ n)).polygonClass = ∑ i, (level i).polygonClass

variable {K}

/-- The actual original broken strip, with length definitionally `N`. -/
def SelectedBreaking.toBrokenStrip
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (B : SelectedBreaking K u σ c p) : BrokenStrip input output :=
  ⟨N, B.chord, B.output_eq, B.input_eq, B.level, B.nonstationary⟩

/-- The defining breaking relation uses the original centres `c` and the
original subsequence `σ`; all physical jets, energy and class are retained. -/
theorem SelectedBreaking.converges
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (B : SelectedBreaking K u σ c p) :
    StripConvergesWithoutBubbles (u ∘ σ) B.toBrokenStrip := by
  refine ⟨c, B.separated, B.smooth_at_centres, ?_, B.class_conservation⟩
  change Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (B.level i).energy))
  rw [B.energy_sum]
  convert (tendsto_const_nhds :
    Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy)) using 1
  funext n
  exact B.source_energy (σ n)

/-- The exact original energy is the full broken-strip energy. -/
theorem SelectedBreaking.energy_eq
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (B : SelectedBreaking K u σ c p) : B.toBrokenStrip.energy = (u 0).energy :=
  B.energy_sum

/-- The sole level has certified full native index two at the original weight. -/
theorem SelectedBreaking.full_index_two_of_one
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (B : SelectedBreaking K u σ c p) (hOne : N = 1) (i : Fin N) :
    TrineSpatialSectionHasIndex (B.level i) (B.transport i) K.weight 2 := by
  simpa only [B.one_index hOne i] using B.actualIndex i

/-- Both levels have certified full native index one at the original weight. -/
theorem SelectedBreaking.full_index_one_of_two
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (B : SelectedBreaking K u σ c p) (hTwo : N = 2) (i : Fin N) :
    TrineSpatialSectionHasIndex (B.level i) (B.transport i) K.weight 1 := by
  simpa only [B.two_index hTwo i] using B.actualIndex i

variable (K)

/-- Concentration-free selected profiles of an original certified index-two
sequence give its exact matched smooth breaking. This accepts the full
`Fin N` output of the selected-family producer, proves it nonempty, derives
the source energy bound and constructs every target clause. No packet,
weight, selected profile, translation or subsequence is replaced. -/
theorem exists_selectedBreaking
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hσ : StrictMono σ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    Nonempty (SelectedBreaking K u σ c p) := by
  classical
  have hN := selected_family_nonempty K u hSourceIndex σ c hSmall
  cases N with
  | zero => omega
  | succ N =>
    have H := selected_profile_accounting K u hSourceIndex σ c p hOrder hSmall hZ
    let chords : Fin (N + 1 + 1) →
        HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators :=
      Fin.cases (p 0).output (fun i ↦ (p i).input)
    have hInput (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
    have hOutput (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        exact H.matched j
    have hRetarget (i : Fin (N + 1)) :
        ∃ (v : Strip (K.family.data K.parameter) (chords i.succ) (chords i.castSucc))
          (hv : v.Nonstationary)
          (T : StripProductTransport (trineSpatialIndexedMap v.map)),
          v.map = (p i).strip.map ∧ v.energy = (p i).strip.energy ∧
          v.polygonClass = (p i).strip.polygonClass ∧
          (∀ j, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap v.map) j) (T.coords j).matrix) ∧
          TrineSpatialSectionHasIndex v T K.weight (K.localSystem.index (p i).strip) := by
      rw [hInput i, hOutput i]
      exact ⟨(p i).strip, H.nonstationary i, K.localSystem.transport (p i).strip,
        rfl, rfl, rfl, K.localSystem.certified (p i).strip, K.localSystem.hasIndex (p i).strip⟩
    choose v hv T hMap hEnergy hClass hCert hIndex using hRetarget
    refine ⟨{
      chord := chords
      output_eq := H.output_eq.symm
      input_eq := (hInput (Fin.last N)).trans H.input_eq
      profile_input := hInput
      profile_output := hOutput
      level := v
      nonstationary := hv
      original_map := hMap
      original_energy := hEnergy
      original_class := hClass
      transport := T
      certified := hCert
      actualIndex := hIndex
      one_index := fun hOne i ↦ H.index_two_of_one (by omega) i
      two_index := fun hTwo i ↦ H.index_one_of_two (by omega) i
      isolated := ?_
      strictMono := hσ
      length_pos := Nat.succ_pos N
      length_le_two := by have h := H.extraLevels_le_one; omega
      separated := hOrder
      smooth_at_centres := ?_
      source_energy := H.source_energy
      energy_sum := ?_
      class_conservation := ?_
    }⟩
    · intro hTwo i
      apply isolated_of_actualIndex_one K (v i) (hv i) (T i) (hCert i)
      simpa only [H.index_one_of_two (by omega) i] using hIndex i
    · intro i
      simpa only [Function.comp_apply, hMap] using
        trineSelectedStripProfile_smooth_convergence (p i) (hZ i)
    · simpa only [hEnergy] using H.energy_sum
    · simpa only [hClass] using H.class_conservation

/-- Concrete original-relation consumer of the constructed same-profile
breaking. The record additionally exposes the unchanged profile maps,
the original-centre all-order convergence and the certified transports. -/
theorem exists_same_profile_brokenStrip
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hσ : StrictMono σ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ B : SelectedBreaking K u σ c p,
      StripConvergesWithoutBubbles (u ∘ σ) B.toBrokenStrip ∧
      B.toBrokenStrip.length = N ∧ 1 ≤ B.toBrokenStrip.length ∧ B.toBrokenStrip.length ≤ 2 ∧
      B.toBrokenStrip.energy = (u 0).energy ∧
      (B.toBrokenStrip.length = 1 → ∀ i,
        TrineSpatialSectionHasIndex (B.toBrokenStrip.level i) (B.transport i) K.weight 2) ∧
      (B.toBrokenStrip.length = 2 → ∀ i,
        TrineSpatialSectionHasIndex (B.toBrokenStrip.level i) (B.transport i) K.weight 1 ∧
        IsOpen ({(stripPoint (K.family.data K.parameter) (B.toBrokenStrip.chord i.succ)
          (B.toBrokenStrip.chord i.castSucc) ⟨B.toBrokenStrip.level i, B.toBrokenStrip.nonstationary i⟩)} :
            Set (Floer.StripModuli (B.toBrokenStrip.chord i.succ)
              (B.toBrokenStrip.chord i.castSucc)))) := by
  obtain ⟨B⟩ := exists_selectedBreaking K u hSourceIndex σ c p hσ hOrder hSmall hZ
  exact ⟨B, B.converges, rfl, B.length_pos, B.length_le_two, B.energy_eq,
    fun hOne i ↦ B.full_index_two_of_one hOne i,
    fun hTwo i ↦ ⟨B.full_index_one_of_two hTwo i, B.isolated hTwo i⟩⟩

end JainFirst.Unconditional.NativeTrineIndexTwoBreaking
