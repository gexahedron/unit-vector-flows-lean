module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightNeck
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseChart
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseLocal
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# N3a: the literal preglue is jointly smooth in the neck length on the middle band

Package N3a of `research/agents/stage_gluing/neck_continuity/PLAN.md` (§6): the frozen Prop
`LiteralPreglueJointlySmooth G φ` (`NeckContinuity/Packages.lean`).

* **The interpolated chart coordinate** (`contDiffOn_chordPreglueCoordinate_neck`). For one common
  chart `ψ`, the TauCeti interpolation `ξ_R z = β(z.1) ψ(UL(z + (R,0))) + β(-z.1) ψ(VR(z - (R,0)))`
  of the two translated straightened strips (`chordFlowChartPreglueCoordinate`) is one jointly
  `C^∞` function of `(R, z)` on `Ici N ×ˢ chordPreglueBuffer`, as soon as both translated strips are
  read in the chart source there. Only the smoothness of the two fixed straightened strips up to the
  sides, of the chart, and of the cutoff enter.
* **Height stages** (`literalPreglueJointlySmooth_height`, `s ≠ ∅`). The certificate is the chart
  preglue in the chart selected from the middle chord before the strips and the neck
  (`physicalPreglue_of_originalConstruction`); on the buffer it is the stationary tube over `ξ_R`
  (`chordFlowPreglue_eq_tube_of_buffer`), and its straightening is `ψ.symm (ξ_R z)`
  (`straightened_eq_chart_symm_of_tube`). The threshold `N` is where the two translated strips are
  in the chart source and `ξ_R` is in a ball inside the chart target, on the whole buffer
  (`eventually_chordFlowPreglue_coordinate_buffer`). Then `Φ (R, z) = chartSymmRaw ψ (ξ_R z)`.
* **Base stage** (`literalPreglueJointlySmooth_base`, `s = ∅`). The certificate is a vertex packet
  (`BaseNeck.exists_basePacket_of_construction`), and the straightened preglue at the dart
  `ι⟨j, k⟩` is `toPi (ψ_j.symm (ξ_{j,R} z)) k` (`BaseNeck.straightened_eq_chart`), with the vertex
  charts `ψ_j` fixed by the middle chord. `Φ (R, z) d` is that readout at `ι⁻¹ d`; one threshold for
  all (finitely many) vertices.

The formula holds for every certificate of the pair at every neck `R ≥ N`, so no uniqueness of the
preglue is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue JainFirst.Pairwise.TrineReindex
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## The interpolated chart coordinate -/

/-- **Joint smoothness of the interpolated chart coordinate.** If, for every neck `R ≥ N` and every
point of the buffer `|z.1| ≤ 2` of the closed strip, both translated straightened strips are read in
the chart source, then `(R, z) ↦ ξ_R z` is jointly `C^∞` on `Ici N ×ˢ chordPreglueBuffer` (up to both
sides of the strip). -/
theorem contDiffOn_chordPreglueCoordinate_neck {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] {form : TauCeti.SmoothTwoForm I M} (A : StripData form) (hω : form.IsSymplectic)
    {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {N : ℝ}
    (hSource : ∀ R : ℝ, N ≤ R → ∀ z ∈ chordPreglueBuffer,
      stripMap (chordFlowStraightenedMap hω.isNondegenerate u) (z + (R, 0)) ∈ ψ.source ∧
        stripMap (chordFlowStraightenedMap hω.isNondegenerate v) (z - (R, 0)) ∈ ψ.source) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ chordFlowChartPreglueCoordinate A hω u v ψ p.1 p.2)
      (Ici N ×ˢ chordPreglueBuffer) := by
  have hplus : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2 + (p.1, (0 : ℝ))) :=
    contDiff_snd.add (contDiff_fst.prodMk contDiff_const)
  have hminus : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2 - (p.1, (0 : ℝ))) :=
    contDiff_snd.sub (contDiff_fst.prodMk contDiff_const)
  have hmp : MapsTo (fun p : ℝ × (ℝ × ℝ) ↦ p.2 + (p.1, (0 : ℝ))) (Ici N ×ˢ chordPreglueBuffer)
      Floer.closedStrip := by
    intro p hp
    change (p.2 + (p.1, (0 : ℝ))).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hp.2.2
  have hmm : MapsTo (fun p : ℝ × (ℝ × ℝ) ↦ p.2 - (p.1, (0 : ℝ))) (Ici N ×ˢ chordPreglueBuffer)
      Floer.closedStrip := by
    intro p hp
    change (p.2 - (p.1, (0 : ℝ))).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using hp.2.2
  have hU : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞
      (fun p : ℝ × (ℝ × ℝ) ↦
        stripMap (chordFlowStraightenedMap hω.isNondegenerate u) (p.2 + (p.1, (0 : ℝ))))
      (Ici N ×ˢ chordPreglueBuffer) :=
    (chordFlowStraightenedMap_smooth hω.isNondegenerate u).comp hplus.contMDiff.contMDiffOn hmp
  have hV : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞
      (fun p : ℝ × (ℝ × ℝ) ↦
        stripMap (chordFlowStraightenedMap hω.isNondegenerate v) (p.2 - (p.1, (0 : ℝ))))
      (Ici N ×ˢ chordPreglueBuffer) :=
    (chordFlowStraightenedMap_smooth hω.isNondegenerate v).comp hminus.contMDiff.contMDiffOn hmm
  have hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
      ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate u) (p.2 + (p.1, (0 : ℝ)))))
      (Ici N ×ˢ chordPreglueBuffer) :=
    (ψ.contMDiffOn.comp hU fun p hp ↦ (hSource p.1 hp.1 p.2 hp.2).1).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
      ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate v) (p.2 - (p.1, (0 : ℝ)))))
      (Ici N ×ˢ chordPreglueBuffer) :=
    (ψ.contMDiffOn.comp hV fun p hp ↦ (hSource p.1 hp.1 p.2 hp.2).2).contDiffOn
  have hEq : (fun p : ℝ × (ℝ × ℝ) ↦ chordFlowChartPreglueCoordinate A hω u v ψ p.1 p.2) =
      fun p : ℝ × (ℝ × ℝ) ↦
        TauCeti.Floer.pregluingCutoff p.2.1 •
            ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate u) (p.2 + (p.1, (0 : ℝ)))) +
          TauCeti.Floer.pregluingCutoff (-p.2.1) •
            ψ (stripMap (chordFlowStraightenedMap hω.isNondegenerate v)
              (p.2 - (p.1, (0 : ℝ)))) := by
    funext p
    simp only [chordFlowChartPreglueCoordinate, TauCeti.Floer.preglue, Function.comp_apply,
      sub_zero, zero_add]
  rw [hEq]
  exact ((TauCeti.Floer.contDiff_pregluingCutoff.comp
      (contDiff_fst.comp contDiff_snd)).contDiffOn.smul hu).add
    ((TauCeti.Floer.contDiff_pregluingCutoff.comp
      (contDiff_fst.comp contDiff_snd).neg).contDiffOn.smul hv)

/-- The middle band of the closed strip is the buffer. -/
theorem band_subset_buffer (N : ℝ) :
    Ici N ×ˢ {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2} ⊆ Ici N ×ˢ chordPreglueBuffer := by
  rintro ⟨R, z⟩ ⟨hR, hz, hz2⟩
  exact ⟨hR, abs_le.mp hz2, hz⟩

/-! ## Height stages -/

/-- **N3a at a height stage.** On the band `|z.1| ≤ 2` the raw straightened literal preglue is the
raw inverse of the selected chart at the interpolated coordinate, a jointly smooth function of
`(R, z)` from a threshold `N` on. -/
theorem literalPreglueJointlySmooth_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ N : ℝ, ∃ Φ : ℝ × (ℝ × ℝ) → (Dart E → Fin 3 → ℝ),
      ContDiffOn ℝ ∞ Φ (Ici N ×ˢ {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2}) ∧
      ∀ (R : ℝ), N ≤ R → ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
          Transport.rawMap G a (FullPhysicalPreglue.core G (h.physical G φ P)) z = Φ (R, z) := by
  have h0 : (0 : Dart E → EuclideanSpace ℝ (Fin 2)) ∈
      (selectedChart G φ P hs middle).chart.target :=
    (selectedChart G φ P hs middle).center_zero ▸
      (selectedChart G φ P hs middle).chart.map_source (selectedChart G φ P hs middle).center_mem
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (selectedChart G φ P hs middle).chart.open_target 0 h0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_chordFlowPreglue_coordinate_buffer (P.data s)
    (sphereProductForm_isSymplectic (Dart E)) u v (selectedChart G φ P hs middle).chart
    (selectedChart G φ P hs middle).center_mem (selectedChart G φ P hs middle).center_zero hr)
  refine ⟨N, fun p ↦ chartSymmRaw (selectedChart G φ P hs middle).chart
    (chordFlowChartPreglueCoordinate (P.data s) (sphereProductForm_isSymplectic (Dart E)) u v
      (selectedChart G φ P hs middle).chart p.1 p.2), ?_, ?_⟩
  · have hξ := contDiffOn_chordPreglueCoordinate_neck (P.data s)
      (sphereProductForm_isSymplectic (Dart E)) u v (selectedChart G φ P hs middle).chart (N := N)
      fun R hR z hz ↦ ⟨(hN R hR z hz).1, (hN R hR z hz).2.1⟩
    exact ((chartSymmRaw_contDiffOn (selectedChart G φ P hs middle).chart).comp hξ
      fun p hp ↦ hball (hN p.1 hp.1 p.2 hp.2).2.2).mono (band_subset_buffer N)
  · intro R hR m h z hz hz2
    have hm := physicalPreglue_of_originalConstruction G φ P hs h
    have hzB : z ∈ chordPreglueBuffer := ⟨abs_le.mp hz2, hz⟩
    obtain ⟨hu, hv, -⟩ := hN R hR z hzB
    have hx := (hm.1 hz).trans (chordFlowPreglue_eq_tube_of_buffer (P.data s)
      (sphereProductForm_isSymplectic (Dart E)) u v (selectedChart G φ P hs middle).chart R hu hv)
    have hst := straightened_eq_chart_symm_of_tube G a hH (h.physical G φ P)
      (selectedChart G φ P hs middle).chart hz hx
    funext d
    exact congrArg (fun p : Dart E → UnitSphere ↦ WithLp.ofLp (p d : Vec3)) hst

/-! ## The base stage -/

/-- **N3a at the base stage.** On the band `|z.1| ≤ 2` the raw straightened literal preglue at the
dart `ι⟨j, k⟩` is the `k`-th raw readout of the inverse vertex chart `ψ_j` at the interpolated
coordinate of the two local strips, a jointly smooth function of `(R, z)` from one threshold `N` on
for all vertices. -/
theorem literalPreglueJointlySmooth_base {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (a : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ N : ℝ, ∃ Φ : ℝ × (ℝ × ℝ) → (Dart E → Fin 3 → ℝ),
      ContDiffOn ℝ ∞ Φ (Ici N ×ˢ {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2}) ∧
      ∀ (R : ℝ), N ≤ R → ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P ∅ input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
          Transport.rawMap G a (FullPhysicalPreglue.core G (h.physical G φ P)) z = Φ (R, z) := by
  classical
  have h0 (j : V) : (0 : TrineAmbient.TrineArcFibre) ∈ (baseChart G φ P middle j).chart.target :=
    (baseChart G φ P middle j).center_zero ▸
      (baseChart G φ P middle j).chart.map_source (baseChart G φ P middle j).center_mem
  have hr (j : V) := Metric.isOpen_iff.mp (baseChart G φ P middle j).chart.open_target 0 (h0 j)
  choose r hr hball using hr
  have hBuf (j : V) := eventually_chordFlowPreglue_coordinate_buffer (F.data aL)
    isSymplectic_trineProductForm (baseStrip G φ P j u) (baseStrip G φ P j v)
    (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
    (baseChart G φ P middle j).center_zero (hr j)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hBuf)
  refine ⟨N, fun p d ↦ WithLp.ofLp (toPi
    ((baseChart G φ P middle ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1).chart.symm
      (chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1 u)
        (baseStrip G φ P ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1 v)
        (baseChart G φ P middle ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1).chart
        p.1 p.2)) ((Unconditional.PSS.vertexDartEquiv G φ).symm d).2 : Vec3), ?_, ?_⟩
  · refine contDiffOn_pi.2 fun d ↦ ?_
    have hξ := contDiffOn_chordPreglueCoordinate_neck (F.data aL) isSymplectic_trineProductForm
      (baseStrip G φ P ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1 u)
      (baseStrip G φ P ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1 v)
      (baseChart G φ P middle ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1).chart (N := N)
      fun R hR z hz ↦ ⟨(hN R hR _ z hz).1, (hN R hR _ z hz).2.1⟩
    exact ((BaseNeck.contDiffOn_chartReadout
      (baseChart G φ P middle ((Unconditional.PSS.vertexDartEquiv G φ).symm d).1).chart
      ((Unconditional.PSS.vertexDartEquiv G φ).symm d).2).comp hξ
        fun p hp ↦ hball _ (hN p.1 hp.1 _ p.2 hp.2).2.2).mono (band_subset_buffer N)
  · intro R hR m h z hz hz2
    obtain ⟨B, hB⟩ := BaseNeck.exists_basePacket_of_construction G φ P h
    have hzB : z ∈ chordPreglueBuffer := ⟨abs_le.mp hz2, hz⟩
    funext d
    have hd : d = (Unconditional.PSS.vertexDartEquiv G φ)
        ((Unconditional.PSS.vertexDartEquiv G φ).symm d) :=
      ((Unconditional.PSS.vertexDartEquiv G φ).apply_symm_apply d).symm
    dsimp only
    conv_lhs => rw [hd]
    generalize (Unconditional.PSS.vertexDartEquiv G φ).symm d = x
    obtain ⟨j, k⟩ := x
    exact congrArg (fun p : UnitSphere ↦ WithLp.ofLp (p : Vec3))
      (BaseNeck.straightened_eq_chart G φ P (h.physical G φ P) B hB a hH j k hz
        (hN R hR j z hzB).1 (hN R hR j z hzB).2.1)

/-! ## The frozen package statement -/

/-- **N3a, `LiteralPreglueJointlySmooth`.** -/
theorem literalPreglueJointlySmooth {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : LiteralPreglueJointlySmooth G φ := by
  intro axes ε F aL P s input middle output u v a hH
  rcases eq_or_ne s ∅ with rfl | hs
  · exact literalPreglueJointlySmooth_base G φ P input middle output u v a hH
  · exact literalPreglueJointlySmooth_height G φ P hs input middle output u v a hH

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
