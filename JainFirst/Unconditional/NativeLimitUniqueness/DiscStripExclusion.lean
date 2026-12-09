module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
public import JainFirst.Unconditional.NativeLimitUniqueness.Density
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Separation

/-!
# A genuine strip profile cannot be a pure disc limit

Every nonstationary strip captures positive original energy in a fixed
compact interior window. Longitudinal translation preserves its separation
from both strip boundaries. Such a window is eventually outside every
shrinking boundary disc core, independently of the relative nodes.

The theorem below uses the same mass for capture and exhaustion. The
physical native density adapters supply these hypotheses; no relative-centre
bound, no zero Hamiltonian hypothesis and no alternative strip scale is used.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A point in a fixed interior slab stays that far from both actual strip
boundary centres, whatever their longitudinal coordinate. -/
theorem slab_le_boundaryCentre_distance {z : ℂ} {δ : ℝ}
    (hz : δ ≤ z.im ∧ z.im ≤ 1 - δ) (upper : Bool) (a : ℝ) :
    δ ≤ dist z (boundaryAffine upper a 1 0) := by
  have h := Complex.abs_im_le_norm (z - boundaryAffine upper a 1 0)
  cases upper
  · have hb : |z.im| ≤ dist z (boundaryAffine false a 1 0) := by
      simpa [boundaryAffine, Complex.dist_eq] using h
    exact hz.1.trans ((le_abs_self _).trans hb)
  · have hb : |z.im - 1| ≤ dist z (boundaryAffine true a 1 0) := by
      simpa [boundaryAffine, Complex.dist_eq] using h
    have ha := neg_le_abs (z.im - 1)
    linarith [hz.2]

/-- Every original longitudinal translate of an interior window lies
outside a sufficiently small boundary core. -/
theorem translated_slab_outside_boundary_core {K : Set ℂ} {δ r : ℝ}
    (hK : ∀ z ∈ K, δ ≤ z.im ∧ z.im ≤ 1 - δ) (hr : r < δ)
    (upper : Bool) (node shift : ℝ) :
    affineFootprint (shift : ℂ) 1 K ⊆
      (closedBall (boundaryAffine upper node 1 0) r)ᶜ := by
  rintro z ⟨w, hw, rfl⟩ hball
  have hslab : δ ≤ ((shift : ℂ) + (1 : ℝ) • w).im ∧
      ((shift : ℂ) + (1 : ℝ) • w).im ≤ 1 - δ := by
    simpa only [one_smul, Complex.add_im, Complex.ofReal_im, zero_add] using hK w hw
  have hdist := slab_le_boundaryCentre_distance hslab upper node
  exact (not_le_of_gt hr) (hdist.trans (mem_closedBall.1 hball))

/-- Positive original mass in one translated interior window contradicts
exhaustion by a vanishing boundary disc core. All node sequences may be
arbitrary; the exclusion uses their original physical boundary positions. -/
theorem not_positive_interior_mass_and_disc_exhaustion
    (mass : ℕ → Set ℂ → ℝ) (upper : Bool) (node scale shift : ℕ → ℝ)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hexhaust : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ S : Set ℂ,
        S ⊆ (closedBall (boundaryAffine upper (node n) 1 0) (scale n * R))ᶜ →
          mass n S < η)
    {K : Set ℂ} {δ m : ℝ} (hδ : 0 < δ)
    (hK : ∀ z ∈ K, δ ≤ z.im ∧ z.im ≤ 1 - δ) (hm : 0 < m)
    (hlimit : Tendsto (fun n ↦ mass n (affineFootprint (shift n : ℂ) 1 K))
      atTop (𝓝 m)) : False := by
  have hhalf : 0 < m / 2 := half_pos hm
  obtain ⟨R, _hR, hR⟩ := hexhaust (m / 2) hhalf
  have hsmall : ∀ᶠ n in atTop, scale n * R < δ := by
    have ht : Tendsto (fun n ↦ scale n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hscale.mul_const R
    exact ht.eventually (gt_mem_nhds hδ)
  have hlarge : ∀ᶠ n in atTop,
      m / 2 < mass n (affineFootprint (shift n : ℂ) 1 K) :=
    hlimit.eventually (lt_mem_nhds (half_lt_self hm))
  obtain ⟨n, hnsmall, hnlarge, hnR⟩ := (hsmall.and (hlarge.and hR)).exists
  have hsub := translated_slab_outside_boundary_core hK hnsmall upper (node n) (shift n)
  exact (not_lt_of_ge hnlarge.le) (hnR _ hsub)

section Physical

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {i o i' o' : HamiltonianChord A L₀ L₁}

/-- A nonstationary strip reading on the original sequence is incompatible
with exhaustion of that same sequence's Hamiltonian energy by a shrinking
boundary disc core. The two readings keep their original, unrelated centres. -/
theorem not_strip_reading_and_disc_exhaustion
    (hMass : CompactMassReadback A L₀ L₁)
    (w : ℕ → Strip A i o) (v : Strip A i' o') (shift : ℕ → ℝ)
    (hv : v.Nonstationary)
    (hread : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (shift n,0)))
        (stripMap v.map) atTop K)
    (upper : Bool) (node scale : ℕ → ℝ)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hexhaust : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ S : Set ℂ,
        S ⊆ (closedBall (boundaryAffine upper (node n) 1 0) (scale n * R))ᶜ →
          (∫ z in S, (w n).complexDensity z) < η) : False := by
  obtain ⟨K, δ, mass, _hK, hδ, hslab, hmass, hlimit⟩ :=
    exists_positive_translated_mass hMass w v shift hv hread
  exact not_positive_interior_mass_and_disc_exhaustion
    (fun n S ↦ ∫ z in S, (w n).complexDensity z) upper node scale shift
    hscale hexhaust hδ hslab hmass hlimit

end Physical

end JainFirst.Unconditional.NativeLimitUniqueness
