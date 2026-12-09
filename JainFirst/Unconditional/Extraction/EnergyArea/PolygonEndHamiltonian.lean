module

public import JainFirst.Unconditional.Extraction.EnergyArea.EndFluxCalculus
public import JainFirst.Floer.PerturbationConditions
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.PolygonDataTransport
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The actual pulled-back Hamiltonian one-form and its limiting end values. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "OneForm" => (ℂ [⋀^Fin 1]→L[ℝ] ℝ)

private theorem coe_chordParameter_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (chordParameter t : ℝ) = t := by
  change (projIcc 0 1 zero_le_one t : ℝ) = t
  exact congrArg (fun q : ChordInterval ↦ (q : ℝ)) (projIcc_of_mem zero_le_one ht)

/-- Retract extended strip coordinates onto the prescribed closed half-strip. -/
@[expose] def projectEndPoint {n : ℕ} (i : Fin (n + 1)) (q : ℝ × ℝ) : ℝ × ℝ :=
  (if i = 0 then min q.1 0 else max q.1 0, (chordParameter q.2 : ℝ))

theorem continuous_projectEndPoint {n : ℕ} (i : Fin (n + 1)) : Continuous (projectEndPoint i) := by
  have hs : Continuous (fun q : ℝ × ℝ ↦ if i = 0 then min q.1 0 else max q.1 0) := by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using continuous_fst.min continuous_const
    · simpa only [ite_eq_right hi] using continuous_fst.max continuous_const
  exact hs.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

theorem projectEndPoint_mem {n : ℕ} (i : Fin (n + 1)) (q : ℝ × ℝ) :
    projectEndPoint i q ∈ endHalfStrip (decide (i = 0)) := by
  have ht := (chordParameter q.2).property
  by_cases hi : i = 0 <;> simp only [projectEndPoint, hi, decide_true, decide_false, endHalfStrip]
  · exact ⟨min_le_right _ _, ht⟩
  · exact ⟨le_max_right _ _, ht⟩

theorem projectEndPoint_eq {n : ℕ} (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) : projectEndPoint i q = q := by
  have ht : (chordParameter q.2 : ℝ) = q.2 := coe_chordParameter_of_mem hq.2
  by_cases hi : i = 0
  · have hs : q.1 ≤ 0 := by simpa [hi, endHalfStrip] using hq.1
    simp only [projectEndPoint, ite_eq_left hi, min_eq_left hs, ht, Prod.mk.eta]
  · have hs : 0 ≤ q.1 := by simpa [hi, endHalfStrip] using hq.1
    simp only [projectEndPoint, ite_eq_right hi, max_eq_left hs, ht, Prod.mk.eta]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) {L : Fin (n + 1) → Set M}
  {chord : Fin (n + 1) → C(ChordInterval, M)} (u : Polygon D L chord)

/-- The literal one-form `K(u)` on the original source. -/
@[expose] def polygonHamiltonianForm (w : ℂ) : OneForm :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (D.hamiltonianForm w (u.toFun w))

theorem polygonHamiltonianForm_apply (w v : ℂ) :
    polygonHamiltonianForm D u w (fun _ ↦ v) =
      v.re * D.hamiltonianReal w (u.toFun w) + v.im * D.hamiltonianImag w (u.toFun w) := by
  simp only [polygonHamiltonianForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    PolygonData.hamiltonianForm_apply]

theorem contDiffOn_polygonHamiltonianForm :
    ContDiffOn ℝ ∞ (polygonHamiltonianForm D u) d.surface := by
  have hm : MapsTo (fun w : ℂ ↦ (w, u.toFun w)) d.surface (d.surface ×ˢ univ) :=
    fun _ hw ↦ ⟨hw, mem_univ _⟩
  have hs := contMDiffOn_iff_contDiffOn.mp
    (D.smoothReal.comp (contMDiffOn_id.prodMk u.smooth) hm)
  have ht := contMDiffOn_iff_contDiffOn.mp
    (D.smoothImag.comp (contMDiffOn_id.prodMk u.smooth) hm)
  have hK : ContDiffOn ℝ ∞ (fun w ↦ D.hamiltonianForm w (u.toFun w)) d.surface := by
    apply ((hs.smul (contDiffOn_const (c := Complex.reCLM))).add
      (ht.smul (contDiffOn_const (c := Complex.imCLM)))).congr
    intro w _
    rfl
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).contDiff
    |>.comp_contDiffOn hK

theorem polygonHamiltonianForm_exterior {w : ℂ} (hw : w ∈ openDisc) :
    extDeriv (polygonHamiltonianForm D u) w ![1, Complex.I] =
      fderiv ℝ (fun z ↦ D.hamiltonianImag z (u.toFun z)) w 1 -
        fderiv ℝ (fun z ↦ D.hamiltonianReal z (u.toFun z)) w Complex.I := by
  have ha := ((contDiffOn_polygonHamiltonianForm D u).mono
    (DiscBoundaryExpansion.openDisc_subset_surface d)).contDiffAt (isOpen_ball.mem_nhds hw)
  rw [extDeriv_apply_pair_of_differentiableAt (ha.differentiableAt (by simp))]
  simp only [polygonHamiltonianForm_apply, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, zero_mul, one_mul, zero_add, add_zero]

/-- A globally continuous, bounded extension of the Hamiltonian values along
one end. It agrees with the physical values on the entire prescribed half-strip. -/
@[expose] def endHamiltonianValue (pair : StripData form) (i : Fin (n + 1)) (q : ℝ × ℝ) : ℝ :=
  pair.hamiltonian ((projectEndPoint i q).2, u.toFun ((D.endChart i).toFun (projectEndPoint i q)))

theorem endHamiltonianValue_eq (pair : StripData form) (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    endHamiltonianValue D u pair i q = pair.hamiltonian (q.2, u.toFun ((D.endChart i).toFun q)) := by
  rw [endHamiltonianValue, projectEndPoint_eq i hq]

theorem continuous_endHamiltonianValue (pair : StripData form) (i : Fin (n + 1)) :
    Continuous (endHamiltonianValue D u pair i) := by
  have he : Continuous (fun q : ℝ × ℝ ↦ (D.endChart i).toFun (projectEndPoint i q)) :=
    (D.endChart i).smooth.continuousOn.comp_continuous (continuous_projectEndPoint i)
      (projectEndPoint_mem i)
  have hu : Continuous (fun q : ℝ × ℝ ↦ u.toFun ((D.endChart i).toFun (projectEndPoint i q))) :=
    u.smooth.continuousOn.comp_continuous he fun q ↦ (D.endChart i).mapsTo_surface (projectEndPoint_mem i q)
  exact pair.hamiltonian.contMDiff.continuous.comp (((continuous_projectEndPoint i).snd).prodMk hu)

theorem exists_endHamiltonianValue_bound [CompactSpace M] (pair : StripData form) (i : Fin (n + 1)) :
    ∃ B : ℝ, ∀ q, ‖endHamiltonianValue D u pair i q‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn
    pair.hamiltonian.contMDiff.continuous.continuousOn
  exact ⟨B, fun q ↦ hB _ ⟨(chordParameter q.2).property, mem_univ _⟩⟩

theorem tendsto_endHamiltonianValue (pair : StripData form) (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s : ℝ ↦ endHamiltonianValue D u pair i ((endOrientation i)⁻¹ * s, t)) atTop
      (𝓝 (pair.hamiltonian (t, chord i (chordParameter t)))) := by
  have hid : Tendsto (fun s : ℝ ↦ s) atTop atTop := by
    rw [tendsto_def]
    intro s hs
    exact hs
  have hlen : Tendsto (fun s : ℝ ↦ (endOrientation i)⁻¹ * s) atTop (endFilter (decide (i = 0))) := by
    by_cases hi : i = 0
    · simpa [endOrientation, hi, endFilter] using tendsto_neg_atTop_atBot
    · simpa [endOrientation, hi, endFilter] using hid
  have hu := ((u.asymptotic i).tendsto_at (mem_univ (chordParameter t))).comp hlen
  have ht' : (chordParameter t : ℝ) = t := coe_chordParameter_of_mem (Ioo_subset_Icc_self ht)
  rw [ht'] at hu
  have hH := pair.hamiltonian.contMDiff.continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := t)).prodMk_nhds hu)
  refine hH.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  symm
  apply endHamiltonianValue_eq D u pair i
  by_cases hi : i = 0
  · simpa [endOrientation, hi, endHalfStrip] using And.intro hs (Ioo_subset_Icc_self ht)
  · simpa [endOrientation, hi, endHalfStrip] using And.intro hs (Ioo_subset_Icc_self ht)

end JainFirst.Unconditional.Extraction.EnergyArea
