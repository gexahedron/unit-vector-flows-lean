module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock

/-! Returning to the reference chart changes the maps by a uniformly vanishing amount. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => ChordInterval × ChordInterval
variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationBreakingPreglue Metric

theorem gauge_uniform_on_centre
    {T : ℕ → ℝ} {t : ℝ} (ht : Tendsto T atTop (𝓝 t))
    (v : ℕ → C(Square, Target)) (w : C(Square, Target))
    (hc : CompactReading v (fun _ ↦ 0) w) :
    Tendsto (fun n ↦ dist (sectionGaugePhysicalMap W forward (T n) t (v n)) (v n)) atTop (𝓝 0) := by
  let f (z : ℝ × Target) := ContinuousMap.const Square z.2
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.comp continuous_fst
  let d (z : ℝ × Target) := dist (sectionGaugePhysicalMap W forward z.1 t (f z)) (f z)
  have hd : Continuous d := ((continuous_sectionGaugePhysicalMap_joint W forward).comp
    ((continuous_fst.prodMk continuous_const).prodMk hf)).dist hf
  let K := ({t} : Set ℝ) ×ˢ range w
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_range w.continuous)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h0 : K ⊆ d ⁻¹' Iio (ε/2) := by
    rintro ⟨r,y⟩ ⟨hr,_⟩
    change r = t at hr
    subst r
    change dist (sectionGaugePhysicalMap W forward t t (f (t,y))) (f (t,y)) < ε/2
    rw [sectionGaugePhysicalMap_reference,dist_self]
    exact half_pos hε
  obtain ⟨ρ,hρ,hsmall⟩ := hK.exists_thickening_subset_open (isOpen_Iio.preimage hd) h0
  let B := |t|+2
  have hv := hc (Icc (-B) B ×ˢ Icc (0:ℝ) 1) (isCompact_Icc.prod isCompact_Icc) (fun _ h ↦ h.2)
  filter_upwards [Metric.tendsto_nhds.mp ht ρ hρ,
    ht.eventually (Ioo_mem_nhds (sub_lt_self t zero_lt_one) (lt_add_one t)),
    Metric.tendstoUniformlyOn_iff.mp hv ρ hρ] with n hn hn' hwin
  have hh : ∀ q : Square, dist (sectionGaugePhysicalMap W forward (T n) t (v n) q) (v n q) ≤ ε/2 := by
    rintro ⟨x,y⟩
    have hz := (half_pos hε).le
    rcases chordInterval_cases x with rfl | rfl | ⟨s,rfl⟩
    · rw [(sectionGaugePhysicalMap_chords W forward (T n) t (v n) y).1,dist_self]
      exact hz
    · rw [(sectionGaugePhysicalMap_chords W forward (T n) t (v n) y).2,dist_self]
      exact hz
    by_cases h : s ∈ Icc (-B) B
    · let q := (stripParameter s,y)
      have hd' : dist (v n q) (w q) < ρ := by
        have h' := hwin (s,(y : ℝ)) ⟨h,y.property⟩
        rw [dist_comm]
        simpa only [stripMap,q,Prod.fst_add,Prod.snd_add,add_zero,projIcc_of_mem zero_le_one y.property]
          using h'
      have hq : (T n,v n q) ∈ thickening ρ K := by
        apply mem_thickening_iff.mpr
        exact ⟨(t,w q),⟨rfl,mem_range_self q⟩,by rw [Prod.dist_eq]; exact max_lt hn hd'⟩
      have hlt : d (T n,v n q) < ε/2 := hsmall hq
      exact (ContinuousMap.dist_apply_le_dist
        (f := sectionGaugePhysicalMap W forward (T n) t (f (T n,v n q)))
        (g := f (T n,v n q)) q).trans hlt.le
    · have htail : s ∈ sourceTails (|t|+2) := by
        rcases lt_or_ge s (-B) with h'|h'
        · exact Or.inl h'.le
        · exact Or.inr (le_of_not_ge fun h₁ ↦ h ⟨h',h₁⟩)
      have he := sectionGaugePhysicalMap_local_tails W forward t hn' htail y
        (sectionGaugePhysicalMap W forward (T n) t (v n))
      rw [sectionGaugePhysicalMap_inverse] at he
      rw [← he,dist_self]
      exact hz
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using
    ((ContinuousMap.dist_le (half_pos hε).le).mpr hh).trans_lt (half_lt_self hε)

end JainFirst.Pairwise.NativeRelativeContinuationMoving
