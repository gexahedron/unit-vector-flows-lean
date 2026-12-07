module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
public import JainFirst.Pairwise.NativeSelectedStageProfileNonempty
public import JainFirst.Floer.NativeStripC0SmoothStageProfiles
public import JainFirst.Floer.BrokenStrips
import all JainFirst.StripCompactnessRescaling

/-!
# Breaking on the retained ordinary-stage profiles

The supplied ordered profiles, source subsequence and translation centres
are retained literally.  The original full chord matching constructs a
broken strip from those profiles.  Its values and every closed-strip chart
jet converge along the supplied centres, and its complete energy and
integral relative class are conserved.  No further extraction is made.

The record below exposes the centres and heterogeneous equality of the
actual strips, so a downstream retained-section index cannot be transported
merely from equality of physical maps.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStageIndexTwoBreaking

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients
open OrdinaryStage OrderedLevels
open JainFirst.Pairwise.NativeSelectedStageLowDimConservation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- A breaking built from exactly the supplied ordinary-stage profiles.
The actual strips, full ends, subsequence and centres remain visible. -/
structure RetainedProfileBreaking
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ) where
  /-- The actual broken strip, with the original exterior chords. -/
  chain : BrokenStrip input output
  /-- No profile is dropped, repeated, or added. -/
  length_eq : chain.length = N
  /-- Every full input chord is the retained profile's input. -/
  input_eq : ∀ i, chain.chord i.succ = (p (Fin.cast length_eq i)).input
  /-- Every full output chord is the retained profile's output. -/
  output_eq : ∀ i, chain.chord i.castSucc = (p (Fin.cast length_eq i)).output
  /-- The level is the original strip, transported only along chord equality. -/
  level_heq : ∀ i, HEq (chain.level i) (p (Fin.cast length_eq i)).strip
  /-- The translations are the supplied ordered centres. -/
  centres_ordered : ∀ i j, i < j → Tendsto
    (fun n ↦ c (Fin.cast length_eq j) n - c (Fin.cast length_eq i) n) atTop atTop
  /-- Values and all real chart jets converge at those same centres. -/
  level_convergence : ∀ i,
    let f := fun n (z : ℝ × ℝ) ↦
      stripMap (u (σ n)).map (z.1 + c (Fin.cast length_eq i) n, z.2)
    let g := stripMap (chain.level i).map
    TendstoLocallyUniformlyOn f g atTop Floer.closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ Floer.closedStrip ∩ g ⁻¹' (extChartAt (sphereProductModel (Dart E)) x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k
            (extChartAt (sphereProductModel (Dart E)) x ∘ f n) Floer.closedStrip)
          (iteratedFDerivWithin ℝ k
            (extChartAt (sphereProductModel (Dart E)) x ∘ g) Floer.closedStrip) atTop K
  /-- All source energy converges to the energy of these levels. -/
  energy_limit : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 chain.energy)
  /-- The full original integral relative class is conserved. -/
  class_conservation : ∀ᶠ n in atTop, (u (σ n)).polygonClass = chain.polygonClass

/-- The retained-centre conclusion gives the original bubble-free breaking
relation, without changing its subsequence or any component. -/
theorem RetainedProfileBreaking.converges
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ}
    (B : RetainedProfileBreaking G φ P p) :
    StripConvergesWithoutBubbles (u ∘ σ) B.chain :=
  ⟨fun i ↦ c (Fin.cast B.length_eq i), B.centres_ordered,
    B.level_convergence, B.energy_limit, B.class_conservation⟩

/-- A supplied nonempty concentration-free ordered selection gives an
actual breaking on the same subsequence, centres and filled strips.
This construction applies to every ordinary stage, including the empty
stage; no index or regularity premise is used in this geometric step. -/
theorem exists_retainedProfileBreaking
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output} {A : ℝ}
    (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} (hN : 0 < N) {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    Nonempty (RetainedProfileBreaking G φ P p) := by
  classical
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
      (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2
    obtain ⟨hEnergyLimit, hClassLimit⟩ :=
      ordinaryStage_selected_noBubble_conservation G φ P hA p hLevels hZ
    let chords : Fin (N + 1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases (p 0).output (fun i ↦ (p i).input)
    have hInput (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
    have hOutput (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        exact hMatch j
    have hRetarget (i : Fin (N + 1)) :
        ∃ (v : Strip (P.data stage) (chords i.succ) (chords i.castSucc))
          (hv : v.Nonstationary),
          HEq v (p i).strip ∧ v.map = (p i).strip.map ∧
          v.energy = (p i).strip.energy ∧ v.polygonClass = (p i).strip.polygonClass := by
      rw [hInput i, hOutput i]
      exact ⟨(p i).strip,
        ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) (hZ i),
        HEq.rfl, rfl, rfl, rfl⟩
    choose v hv hSame hMap hEnergy hClass using hRetarget
    let b : BrokenStrip input output :=
      ⟨N + 1, chords, hOut.symm, (hInput (Fin.last N)).trans hIn, v, hv⟩
    refine ⟨{
      chain := b
      length_eq := rfl
      input_eq := hInput
      output_eq := hOutput
      level_heq := hSame
      centres_ordered := hLevels.2.1.1
      level_convergence := ?_
      energy_limit := ?_
      class_conservation := ?_ }⟩
    · intro i
      change TendstoLocallyUniformlyOn
          (fun n (z : ℝ × ℝ) ↦ stripMap (u (σ n)).map (z.1 + c i n, z.2))
          (stripMap (v i).map) atTop Floer.closedStrip ∧
        ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
          K ⊆ Floer.closedStrip ∩ (stripMap (v i).map) ⁻¹'
            (extChartAt (sphereProductModel (Dart E)) x).source → ∀ k,
          TendstoUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k
              (fun z : ℝ × ℝ ↦ extChartAt (sphereProductModel (Dart E)) x
                (stripMap (u (σ n)).map (z.1 + c i n, z.2))) Floer.closedStrip)
            (iteratedFDerivWithin ℝ k
              (extChartAt (sphereProductModel (Dart E)) x ∘ stripMap (v i).map)
              Floer.closedStrip) atTop K
      simp only [hMap]
      constructor
      · have hC : TendstoLocallyUniformlyOn
            (fun n ↦ ((u (σ n)).longitudinalShift (c i n)).complexMap)
            (p i).strip.complexMap atTop JainFirst.StripCompactness.complexStrip := by
          simpa only [hZ i, Finset.coe_empty, sdiff_empty, Function.comp_apply]
            using (p i).convergence
        let a := Complex.equivRealProdCLM.symm
        have hMaps : MapsTo a Floer.closedStrip JainFirst.StripCompactness.complexStrip := by
          intro z hz
          simpa only [JainFirst.StripCompactness.complexStrip, mem_ofPred_eq, a,
            Complex.equivRealProdCLM_symm_apply_im] using hz
        have hReal := hC.comp a hMaps a.continuous.continuousOn
        have hPhysical : TendstoLocallyUniformlyOn
            (fun n ↦ stripMap ((u (σ n)).longitudinalShift (c i n)).map)
            (stripMap (p i).strip.map) atTop Floer.closedStrip := by
          simpa only [Strip.complexMap, Function.comp_def, a,
            ContinuousLinearEquiv.apply_symm_apply] using hReal
        have hShiftMap (n : ℕ) :
            stripMap ((u (σ n)).longitudinalShift (c i n)).map =
              (fun z : ℝ × ℝ ↦ stripMap (u (σ n)).map (z.1 + c i n, z.2)) := by
          funext z
          simp only [Strip.longitudinalShift_map, stripMap_compactStripShift]
        simpa only [hShiftMap] using hPhysical
      · simpa only [Function.comp_def] using
          nativeStageSelectedProfile_smooth_convergence G φ (p i) (hZ i)
    · change Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (v i).energy))
      simpa only [hEnergy] using hEnergyLimit
    · change ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (v i).polygonClass
      simpa only [hClass] using hClassLimit

end JainFirst.Unconditional.NativeStageIndexTwoBreaking
