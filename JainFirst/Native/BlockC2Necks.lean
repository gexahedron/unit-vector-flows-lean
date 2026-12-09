module

public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Native.CompactnessNecks
public import JainFirst.StripLevelsFinite
public import JainFirst.StripLevelsMatching
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Floer.Strip

/-!
# Uniform transverse neck estimates for the actual four-corner block

The common support atlases construct simultaneous symplectic charts at every
corner. Finiteness of the actual corner set makes both the area constant and a
confinement radius uniform. The estimates do not depend on neck length.

The pointwise proximity of every intervening slice and the small cut speeds
remain explicit geometric conditions. Producing those conditions from a stable
extraction is a separate compactness step; individual-strip tail decay does not
imply them for a sequence.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- Small vertical oscillation puts a boundary-labelled block slice near an actual corner.
The radius is uniform over all continuous slices, without fixing their endpoints. -/
theorem exists_small_block_slice_near_corner (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : C(ChordInterval, Fin 3 → UnitSphere),
      v chordStart ∈ TiltedTorus.vertexTorus t → v chordFinish ∈ trine →
      (∀ r, dist (v r) (v chordStart) < δ) →
      ∃ c : Corner t, ∀ r, dist (v r) c.val < ε := by
  have h₀ : IsCompact (TiltedTorus.vertexTorus t) :=
    isCompact_iff_compactSpace.mpr (lowerSupport_compactSpace t)
  have h₁ : IsCompact (trine : Set (Fin 3 → UnitSphere)) :=
    isCompact_iff_compactSpace.mpr upperSupport_compactSpace
  have hcover : (univ : Set (Fin 3 → UnitSphere)) ∩
      TiltedTorus.vertexTorus t ∩ trine ⊆ range (fun c : Corner t ↦ c.val) := by
    intro p hp
    exact ⟨⟨p, hp.1.2, hp.2⟩, rfl⟩
  obtain ⟨δ, hδ, hs⟩ := StripCompactness.exists_small_slice_near_constant_chord
    isCompact_univ h₀.isClosed h₁.isClosed hcover hε
  refine ⟨δ, hδ, fun v hv₀ hv₁ hosc ↦ ?_⟩
  have hv₀' : v (chordParameter 0) ∈ (univ : Set (Fin 3 → UnitSphere)) ∩
      TiltedTorus.vertexTorus t := by
    refine ⟨mem_univ _, ?_⟩
    simpa only [chordParameter, projIcc_left, chordStart] using hv₀
  have hv₁' : v (chordParameter 1) ∈ (univ : Set (Fin 3 → UnitSphere)) ∩ trine := by
    refine ⟨mem_univ _, ?_⟩
    simpa only [chordParameter, projIcc_right, chordFinish] using hv₁
  obtain ⟨c, hc⟩ := hs (fun r ↦ v (chordParameter r)) hv₀' hv₁' (fun r _ ↦ by
    simpa only [chordParameter, projIcc_left, chordStart] using hosc (chordParameter r))
  refine ⟨c, fun r ↦ ?_⟩
  simpa only [chordParameter, projIcc_of_mem zero_le_one r.property] using hc r r.property

/-- A genuine six-dimensional smooth chart for the actual sphere-product target. -/
abbrev BlockNeckChart := PartialDiffeomorph vertexModel
  𝓘(ℝ, BoundaryCoordinates (finrank ℝ (Fin 3 → ℝ))) (Fin 3 → UnitSphere)
  (BoundaryCoordinates (finrank ℝ (Fin 3 → ℝ))) ∞

private def NeckEstimate (t : ℝ) (ψ : BlockNeckChart) (B : ℝ) : Prop :=
  ∀ {input output : Chord t} (u : NativeInterface.Strip input output)
    (a b q : ℝ), a < b → 0 ≤ q →
    MapsTo (stripMap u.map) (Icc a b ×ˢ Icc (0 : ℝ) 1) ψ.source →
    (∀ s ∈ ({a, b} : Set ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ stripMap u.map) (Icc a b ×ˢ Icc (0 : ℝ) 1)
        (s, r) (0, 1)‖ ≤ q) →
    |∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z| ≤ B * q ^ 2

private theorem exists_corner_neck_estimate {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ (ψ : BlockNeckChart) (B : ℝ), 0 < B ∧ p.val ∈ ψ.source ∧
      ψ p.val = 0 ∧ NeckEstimate t ψ B := by
  let := lowerSupportCharts t
  let := upperSupportCharts
  let := lowerSupport_isManifold t
  let := upperSupport_isManifold
  let a : vertexTorus t := ⟨p.val, p.property.1⟩
  let b : ↥(trine : Set (Fin 3 → UnitSphere)) := ⟨p.val, p.property.2⟩
  have h := exists_stripEndDarbouxChart (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)) (lowerSupport_lagrangian t)
    upperSupport_lagrangian (p := a) (q := b) rfl
    (block_supports_transverse ht0 ht a b rfl)
  obtain ⟨ψ, Q, hp, hzero, hdisj, hQ₀, hQ₁, hψ₀, hψ₁, hform, _⟩ := h
  rw [Subtype.range_coe] at hψ₀ hψ₁
  obtain ⟨B, hB, hbound⟩ :=
    NativeCompactness.exists_transverse_neck_area_bound hdisj hQ₀ hQ₁
  refine ⟨ψ, B, hB, hp, hzero, ?_⟩
  intro input output u a b q hab hq hmap hcut
  have hu := u.smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  rw [closedStrip_eq_prod] at hu
  have hcoord := StripCompactness.neck_in_symplectic_chart ψ hform hab hu hmap
  have hlo s (hs : s ∈ Icc a b) :
      ψ (stripMap u.map (s, 0)) ∈ boundaryPlane (finrank ℝ (Fin 3 → ℝ)) := by
    have hm : stripMap u.map (s, 0) ∈ ψ.source := hmap ⟨hs, by simp⟩
    apply (hψ₀.apply_mem_iff hm).mpr
    simpa only [stripMap, chordParameter, projIcc_left, chordStart] using
      u.atLower (stripParameter s)
  have hhi s (hs : s ∈ Icc a b) : ψ (stripMap u.map (s, 1)) ∈ Q := by
    have hm : stripMap u.map (s, 1) ∈ ψ.source := hmap ⟨hs, by simp⟩
    apply (hψ₁.apply_mem_iff hm).mpr
    simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using
      u.atUpper (stripParameter s)
  have h := hbound (ψ ∘ stripMap u.map) a b q hab hq hcoord.1 hlo hhi hcut
  have he : (∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z) =
      ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
        StripCompactness.neckAreaWithin (stripEndSymplecticForm (finrank ℝ (Fin 3 → ℝ)))
          (ψ ∘ stripMap u.map) a b z :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcoord.2
  rwa [he]

/-- All block necks have a length-independent area bound in actual simultaneous corner charts.
The same constants work for all four corners and every pair of native endpoint chords. -/
theorem exists_uniform_block_neck_estimate {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ (ψ : Corner t → BlockNeckChart) (B ε : ℝ), 0 < B ∧ 0 < ε ∧
      (∀ p, p.val ∈ (ψ p).source ∧ ψ p p.val = 0) ∧
      ∀ (p : Corner t) {input output : Chord t} (u : NativeInterface.Strip input output)
        (a b q : ℝ), a < b → 0 ≤ q →
        (∀ r : ChordInterval, dist (u.slice a r) p.val < ε) →
        (∀ s ∈ Icc a b, ∃ c : Corner t,
          ∀ r : ChordInterval, dist (u.slice s r) c.val < ε) →
        (∀ s ∈ ({a, b} : Set ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
          ‖fderivWithin ℝ (ψ p ∘ stripMap u.map) (Icc a b ×ˢ Icc (0 : ℝ) 1)
            (s, r) (0, 1)‖ ≤ q) →
        |∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
          stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z| ≤
            B * q ^ 2 := by
  classical
  let := finite_chord ht0 ht
  let : Finite (Corner t) :=
    Finite.of_injective (cornerChordEquiv t) (cornerChordEquiv t).injective
  let : Fintype (Corner t) := Fintype.ofFinite _
  choose ψ C hC hp hzero hbound using exists_corner_neck_estimate ht0 ht
  have hex (p : Corner t) : ∃ r > 0, ball p.val r ⊆ (ψ p).source :=
    Metric.isOpen_iff.mp (ψ p).open_source _ (hp p)
  choose r hr hball using hex
  let radii : Finset ℝ := insert 1 (Finset.univ.image r)
  have hrad : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ρ := radii.min' hrad
  have hρ : 0 < ρ := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · norm_num
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
      exact hr p
  have hρr (p : Corner t) : ρ ≤ r p :=
    Finset.min'_le radii _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, by simp, rfl⟩))
  have hx : Injective (fun p : Corner t ↦ (cornerChord p).val) := by
    intro p q he
    apply Subtype.ext
    exact congrArg (fun f : C(ChordInterval, Fin 3 → UnitSphere) ↦ f chordStart) he
  obtain ⟨η, hη, hsep⟩ :=
    StripCompactness.exists_positive_chord_separation (fun p : Corner t ↦ (cornerChord p).val) hx
  let ε := min η ρ
  let B := 1 + ∑ p, C p
  have hB : 0 < B := by
    have hs : 0 ≤ ∑ p, C p := Finset.sum_nonneg (fun p _ ↦ (hC p).le)
    dsimp [B]
    linarith
  refine ⟨ψ, B, ε, hB, lt_min hη hρ, fun p ↦ ⟨hp p, hzero p⟩, ?_⟩
  intro p input output u a b q hab hq hstart hnear hcut
  have hseparation (c : Corner t) (hne : c ≠ p) :
      3 * ε ≤ dist (cornerChord p).val (cornerChord c).val :=
    (mul_le_mul_of_nonneg_left (min_le_left η ρ) (by norm_num)).trans (hsep p c hne.symm)
  have htube (r' : ChordInterval) : ball ((cornerChord p).val r') ε ⊆ (ψ p).source := by
    change ball p.val ε ⊆ (ψ p).source
    exact (ball_subset_ball ((min_le_right η ρ).trans (hρr p))).trans (hball p)
  have hmap := u.whole_neck_mapsTo_chart (x := fun c : Corner t ↦ cornerChord c)
    (lt_min hη hρ) hseparation hstart hnear htube
  have hb := hbound p u a b q hab hq hmap hcut
  have hCB : C p ≤ B := by
    have hs := Finset.single_le_sum (fun c _ ↦ (hC c).le) (Finset.mem_univ p)
    dsimp [B]
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg q))

/-- Uniform cut-speed decay forces actual strip-neck area to vanish, even when the
selected corner varies with the sequence. The geometric neck hypotheses remain explicit. -/
theorem exists_uniform_block_neck_vanishing {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ (ψ : Corner t → BlockNeckChart) (ε : ℝ), 0 < ε ∧
      (∀ p, p.val ∈ (ψ p).source ∧ ψ p p.val = 0) ∧
      ∀ {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
        (p : ℕ → Corner t) (a b q : ℕ → ℝ), Tendsto q atTop (𝓝 0) →
        (∀ᶠ n in atTop, a n < b n ∧ 0 ≤ q n ∧
          (∀ r : ChordInterval, dist ((u n).slice (a n) r) (p n).val < ε) ∧
          (∀ s ∈ Icc (a n) (b n), ∃ c : Corner t,
            ∀ r : ChordInterval, dist ((u n).slice s r) c.val < ε) ∧
          (∀ s ∈ ({a n, b n} : Set ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
            ‖fderivWithin ℝ (ψ (p n) ∘ stripMap (u n).map)
              (Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1) (s, r) (0, 1)‖ ≤ q n)) →
        Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1,
          stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap (u n).map) z)
          atTop (𝓝 0) := by
  obtain ⟨ψ, B, ε, _, hε, hcenter, hbound⟩ := exists_uniform_block_neck_estimate ht0 ht
  refine ⟨ψ, ε, hε, hcenter, ?_⟩
  intro input output u p a b q hq hneck
  have hlim : Tendsto (fun n ↦ B * q n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using (hq.pow 2).const_mul B
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hneck] with n hn
  simpa only [Real.norm_eq_abs] using hbound (p n) (u n) (a n) (b n) (q n)
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2

end JainFirst.Native.Slice.Block
