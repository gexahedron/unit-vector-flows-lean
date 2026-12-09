module

public import JainFirst.Floer.UnaryStripExpandedEvaluation
public import JainFirst.Floer.Cards.ClassInvariant3Cover
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.Floer.UnaryStripExpandedEvaluation
import all JainFirst.Floer.ExplicitPolygonExpansion
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-! The limiting chords are identified pointwise by the compactified unary source. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval

/-- The expanded unary source on one given marked domain. -/
def expandedUnaryStripSlice (d : PolygonDomain 1) : C(Square, closedDisc) :=
  expandedUnaryStripMap.comp ⟨fun z ↦ (d, z), continuous_const.prodMk continuous_id⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (d : PolygonDomain 1)

local notation "P" => explicitPolygonExpansion (polygonData D d)

/-- Finite strip points use the original embedding of the punctured disc. -/
theorem expandedUnaryStripSlice_finite (s : ℝ) (t : ChordInterval) :
    expandedUnaryStripSlice d (stripParameter s, t) =
      (P).embed ⟨unaryFullStripChart d (s, t), (unaryFullStripChart_bijOn d).mapsTo t.property⟩ := by
  apply Subtype.ext
  rw [explicitPolygonExpansion_embed]
  change expandedUnaryStripValue (d, (stripParameter s, t)) = _
  exact expandedUnaryStripValue_eq d s t

private def endAxis (i : Fin 2) : ChordInterval :=
  if i = 0 then chordStart else chordFinish

private def endTime (i : Fin 2) (t : ChordInterval) : ChordInterval :=
  if i = 0 then reflectedChordParameter t else t

private theorem endTime_endTime (i : Fin 2) (t : ChordInterval) :
    endTime i (endTime i t) = t := by
  by_cases h : i = 0 <;> simp [endTime, h]

private theorem expandedUnaryStripSlice_end (i : Fin 2) (t : ChordInterval) :
    expandedUnaryStripSlice d (endAxis i, t) = (P).endBoundary i (endTime i t) := by
  have hparam : Tendsto (fun s : ℝ ↦ stripParameter (s + endOffset i))
      (endFilter (decide (i = 0))) (𝓝 (endAxis i)) := by
    by_cases hi : i = 0
    · simpa [endAxis, endFilter, hi, Function.comp_def] using
        stripParameter_tendsto_atBot.comp (tendsto_atBot_add_const_right atBot (endOffset i) tendsto_id)
    · simpa [endAxis, endFilter, hi, Function.comp_def] using
        stripParameter_tendsto_atTop.comp (tendsto_atTop_add_const_right atTop (endOffset i) tendsto_id)
  have hg : Continuous (fun p : Square ↦ (expandedUnaryStripSlice d p : ℂ)) :=
    continuous_subtype_val.comp (expandedUnaryStripSlice d).continuous
  have hlim : Tendsto (fun s : ℝ ↦ (expandedUnaryStripSlice d
      (stripParameter (s + endOffset i), t) : ℂ)) (endFilter (decide (i = 0)))
      (𝓝 (expandedUnaryStripSlice d (endAxis i, t) : ℂ)) :=
    hg.continuousAt.tendsto.comp (hparam.prodMk_nhds tendsto_const_nhds)
  have hEnd := ((P).endLimit i).tendsto_at (mem_univ t)
  have htail : ∀ᶠ s : ℝ in endFilter (decide (i = 0)),
      (s, (t : ℝ)) ∈ endHalfStrip (decide (i = 0)) := by
    by_cases hi : i = 0
    · have h : ∀ᶠ s : ℝ in atBot, (s, (t : ℝ)) ∈ endHalfStrip true :=
        (eventually_le_atBot (0 : ℝ)).mono (fun _ hs ↦ ⟨hs,t.property⟩)
      simpa [endFilter, hi] using h
    · have h : ∀ᶠ s : ℝ in atTop, (s, (t : ℝ)) ∈ endHalfStrip false :=
        (eventually_ge_atTop (0 : ℝ)).mono (fun _ hs ↦ ⟨hs,t.property⟩)
      simpa [endFilter, hi] using h
  have hv : Tendsto (fun s : ℝ ↦ (expandedUnaryStripSlice d
      (stripParameter (s + endOffset i), t) : ℂ)) (endFilter (decide (i = 0)))
      (𝓝 ((P).endBoundary i (if i = 0 then chordParameter (1 - (t : ℝ)) else t) : ℂ)) :=
    hEnd.congr' (by
      filter_upwards [htail] with s hs
      have hchart : ((polygonData D d).endChart i).toFun (s, (t : ℝ)) =
          unaryFullStripChart d (s + endOffset i, t) := by
        rw [polygonData_endChart, unaryEndChart_apply, canonicalEndChart_apply]
        rfl
      have hmem := ((polygonData D d).endChart i).mapsTo_surface hs
      simp only [dite_eq_left hmem]
      rw [expandedUnaryStripSlice_finite D d]
      exact congrArg (fun z : d.surface ↦ ((P).embed z : ℂ)) (Subtype.ext hchart))
  have htime : (if i = 0 then chordParameter (1 - (t : ℝ)) else t) = endTime i t := by
    by_cases hi : i = 0
    · simp only [endTime, hi, ite_true]
      exact projIcc_of_mem zero_le_one (reflectedChordParameter t).property
    · simp [endTime, hi]
  have : NeBot (endFilter (decide (i = 0))) := by
    by_cases hi : i = 0
    · simpa [endFilter, hi] using (inferInstance : NeBot (atBot : Filter ℝ))
    · simpa [endFilter, hi] using (inferInstance : NeBot (atTop : Filter ℝ))
  rw [htime] at hv
  exact Subtype.ext (tendsto_nhds_unique hlim hv)

/-- The negative end is the actual output interval, read in reversed time. -/
theorem expandedUnaryStripSlice_output (t : ChordInterval) :
    expandedUnaryStripSlice d (chordStart, t) = (P).endBoundary 0 (reflectedChordParameter t) := by
  simpa [endAxis, endTime] using expandedUnaryStripSlice_end D d 0 t

/-- The positive end is the actual input interval, read in forward time. -/
theorem expandedUnaryStripSlice_input (t : ChordInterval) :
    expandedUnaryStripSlice d (chordFinish, t) = (P).endBoundary 1 t := by
  simpa [endAxis, endTime] using expandedUnaryStripSlice_end D d 1 t

end JainFirst.Floer.UnaryStrip
