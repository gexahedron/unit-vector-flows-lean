module

public import JainFirst.Floer.UnaryStripMapAnalytic
public import JainFirst.Floer.UnaryStripBoundaryLabels
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Strip
import all JainFirst.Floer.Polygon

/-! The original native strip gives a finite-energy solution on every
marked unary domain, with the original energy and all boundary values. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- Labels of the sides preceding output and input, in that order. -/
def unarySideSets (L₀ L₁ : Set M) : Fin 2 → Set M :=
  ![L₁, L₀]

/-- Actual output and input paths, in the order of the two domain marks. -/
def unaryEndPaths (input output : HamiltonianChord D L₀ L₁) : Fin 2 → C(ChordInterval, M) :=
  ![output.val, input.val]

variable (d : PolygonDomain 1) {input output : HamiltonianChord D L₀ L₁}
  (v : Strip D input output)

/-- The original strip read in its actual finite unary disc coordinates. -/
def unaryPolygonMap : ℂ → M :=
  stripMap v.map ∘ unaryStripCoordinate d

/-- On the full closed strip the polygon map has the original strip's values. -/
theorem unaryPolygonMap_fullStrip :
    EqOn (stripMap v.map) (unaryPolygonMap d v ∘ unaryFullStripChart d) closedStrip := by
  intro p hp
  simp only [unaryPolygonMap, comp_apply, unaryStripCoordinate_chart d hp]

/-- The transported physical map is smooth up to both punctured sides. -/
theorem unaryPolygonMap_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (unaryPolygonMap d v) d.surface :=
  v.smooth.comp
    (fun _ hz ↦ (unaryStripCoordinate_contDiffAt d hz).contMDiffAt.contMDiffWithinAt)
    (fun _ hz ↦ unaryStripCoordinate_mem d hz)

private theorem unaryPolygonMap_endChart (i : Fin 2) (s : ℝ) (t : ChordInterval) :
    unaryPolygonMap d v (((polygonData D d).endChart i).toFun (s,t)) =
      v.map (stripParameter (s + endOffset i), t) := by
  rw [polygonData_endChart, unaryEndChart_apply, canonicalEndChart_apply]
  change stripMap v.map (unaryStripCoordinate d (unaryFullStripChart d
    (s + endOffset i, (t : ℝ)))) = _
  rw [unaryStripCoordinate_chart d t.property, stripMap,
    show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]

private theorem unaryPolygonMap_asymptotic (i : Fin 2) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦
      unaryPolygonMap d v (((polygonData D d).endChart i).toFun (s,t)))
      (unaryEndPaths input output i) (endFilter (decide (i = 0))) univ := by
  let r : ChordInterval := if i = 0 then chordStart else chordFinish
  have hr : Tendsto (fun s : ℝ ↦ stripParameter (s + endOffset i))
      (endFilter (decide (i = 0))) (𝓝 r) := by
    fin_cases i
    · simpa [r, endFilter, Function.comp_def] using
        stripParameter_tendsto_atBot.comp (tendsto_atBot_add_const_right atBot (endOffset 0) tendsto_id)
    · simpa [r, endFilter, Function.comp_def] using
        stripParameter_tendsto_atTop.comp (tendsto_atTop_add_const_right atTop (endOffset 1) tendsto_id)
  have hEnd (t : ChordInterval) : v.map (r,t) = unaryEndPaths input output i t := by
    fin_cases i
    · exact v.atOutput t
    · exact v.atInput t
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous v.map.continuous) ε hε
  filter_upwards [Metric.tendsto_nhds.mp hr δ hδ] with s hs t _
  rw [unaryPolygonMap_endChart d v, ← hEnd]
  apply hU
  rwa [dist_prod_same_right, dist_comm]

/-- The literal finite-energy marked polygon furnished by an actual native strip. -/
def polygonOfStrip : Polygon (polygonData D d) (unarySideSets L₀ L₁) (unaryEndPaths input output) where
  toFun := unaryPolygonMap d v
  smooth := unaryPolygonMap_smooth d v
  onSide := by
    intro i z hz
    fin_cases i
    · have hh : (unaryStripCoordinate d z).2 = 1 := unaryTime_onSide_zero d hz
      change (unaryPolygonMap d v z) ∈ L₁
      unfold unaryPolygonMap stripMap
      rw [Function.comp_apply, hh, show chordParameter 1 = chordFinish from
        projIcc_of_mem zero_le_one chordFinish.property]
      exact v.atUpper _
    · have hh : (unaryStripCoordinate d z).2 = 0 := unaryTime_onSide_one d hz
      change (unaryPolygonMap d v z) ∈ L₀
      unfold unaryPolygonMap stripMap
      rw [Function.comp_apply, hh, show chordParameter 0 = chordStart from
        projIcc_of_mem zero_le_one chordStart.property]
      exact v.atLower _
  equation := (unaryMap_equation_iff D d _ v.map (unaryPolygonMap_smooth d v)
    (unaryPolygonMap_fullStrip d v)).2 v.equation
  finiteEnergy := (unaryMap_finiteEnergy_iff D d _ v.map (unaryPolygonMap_smooth d v)
    (unaryPolygonMap_fullStrip d v)).2 v.finiteEnergy
  asymptotic := unaryPolygonMap_asymptotic d v

/-- Passing to the marked unary polygon preserves the original geometric energy. -/
theorem polygonOfStrip_energy : (polygonOfStrip d v).energy = v.energy :=
  unaryMap_energy D d _ v.map (unaryPolygonMap_smooth d v) (unaryPolygonMap_fullStrip d v)

end JainFirst.Floer.UnaryStrip
