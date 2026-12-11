module

public import JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets
public import JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit
public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit
public import JainFirst.Unconditional.PuncturedLevels.MapClause
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Assemble raw physical disc sequences into their assigned full building

The face, filled stationary root, attaching flag, normalized original marked
representative, physical scale sequence and configurations remain fixed.
The six gauge clauses, both native map clauses, both smooth clauses, energy
convergence and quotient identification are derived. The only analytic
inputs are literal physical jets, the original equation clauses at the
same gauges, eventual exact energy and eventual full labelled class.

No collar, quotient embedding, extraction subsequence or previously assumed
native convergence is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscFaceBuildings
  JainFirst.Unconditional.DiscGaugeClauses JainFirst.Unconditional.DiscWindowData
  JainFirst.Unconditional.DiscVertexMapClauses JainFirst.Unconditional.PuncturedLevels
  JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {z : D.Generators a b}

/-- The half-plane readout of the fixed normalized marked disc. -/
def faceHalfPlaneMap (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (v : FaceRep f) (ζ : ℂ) : M :=
  v.val.map.val.toFun ((ζ - Complex.I) / (ζ + Complex.I))

/-- For the original chosen representative the original mark is retained
in the readout; it is not replaced by the value `1` in the original map. -/
theorem faceHalfPlaneMap_faceRepOut
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z) (ζ : ℂ) :
    faceHalfPlaneMap f (faceRepOut f) ζ =
      (Quotient.out (faceFibre f).2.2.2.val).map.val
        (markPoint (Quotient.out (faceFibre f).2.2.2.val) *
          ((ζ - Complex.I) / (ζ + Complex.I))) :=
  (faceRepOut_spec f).2 _

/-- The fixed physical disc scale gives the native window width π ε.
The node is the strip coordinate of the original attaching flag. -/
def physicalFaceGauges (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (d : PolygonDomain 1) (q : ℂ) (c ε : ℕ → ℝ) :
    Fin 2 → ℕ → SphereAutomorphism :=
  discBuildingGauges u d c (fun n ↦ c n + (stripCoordC d q).re)
    (sideTime (faceUpper f)) (fun n ↦ Real.pi * ε n)

/-- These are exactly the physical and equation/accounting inputs of one
raw face sequence. The original native maps are the supplied `u`; a
same-correction consumer must establish their literal physical readback.
There is no full/native map-convergence premise in this record. -/
structure PhysicalFaceSequence
    (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (c ε : ℕ → ℝ) : Prop where
  root_jets : StripJetConvergesOff (I := I) {stripCoordC d q}
    (fun n ↦ levelStripMap (u n).val.2.solution.toFun (u n).val.1 (c n))
    (levelStripMap (stationaryFill D hI.markedStripData hI.closed z d).solution.toFun d 0)
  disc_jets : PhysicalDiscJets (I := I)
    (fun n ζ ↦
      ((unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u n)).val.longitudinalShift
        (c n)).complexMap
          (stripCoordC d q - ((2 * sideTime (faceUpper f) - 1 : ℝ) : ℂ) * (ε n : ℂ) * ζ))
    (faceHalfPlaneMap f v)
  equations : ∀ w, EquationConverges
    (fun n ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (u n).val.1))
    (fun n p ↦ ((D.polygonData 1 ![a, b] (u n).val.1).complexStructure p).toEndomorphism)
    (((faceParametrized hI f d hq v).val.component w).oneForm D J)
    (fun p ↦ ((faceParametrized hI f d hq v).val.component w).structure D J (p : OnePoint ℂ))
    (physicalFaceGauges f u d q c ε w)
    (smoothBuildingLocus D J (faceParametrized hI f d hq v) w)
  exact_energy : ∀ᶠ n in atTop, (u n).val.2.solution.energy = v.val.map.val.area form
  original_class : ∀ᶠ n in atTop, D.configurationClass ![a, b] (unaryInputs D a b z) z (u n) =
    JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 (faceFibre f).2.2.1.val

/-- The single excluded physical point is exactly the original root node.
This is a consequence of the assigned face data and the source-coordinate
inverse, rather than an extra concentration assumption. -/
theorem root_node_avoid
    (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f) :
    ∀ p ∈ d.surface, (p : OnePoint ℂ) ∈
      buildingLocus D J (faceParametrized hI f d hq v) 0 →
      stripCoordC d p ∉ ({stripCoordC d q} : Finset ℂ) := by
  have hv : (faceParametrized hI f d hq v).val.component 0 =
      .main 1 ![a, b] (unaryInputs D a b z) z d
        (stationaryFill D hI.markedStripData hI.closed z d) := rfl
  apply (stripCoord_avoid_buildingLocus_iff hv {stripCoordC d q}).2
  intro p hp _
  have hpq : p = stripCoordC d q := by simpa only [Finset.mem_coe, Finset.mem_singleton] using hp
  subst p
  refine ⟨⟨0, by change 0 < 1; decide⟩, (q : OnePoint ℂ),
    ((1 : ℂ) : OnePoint ℂ), rfl, Or.inl ⟨rfl, ?_⟩⟩
  rw [stripCoordC_re, stripCoordC_im]
  change (unaryFullStripChart d (unaryStripCoordinate d q) : OnePoint ℂ) = (q : OnePoint ℂ)
  exact congrArg (fun p : ℂ ↦ (p : OnePoint ℂ))
    (unaryStripChart_coordinate d (d.side_subset_surface (faceSideIndex f) hq))

/-- All eleven conjunct groups of the native parametrized convergence
definition follow from the literal raw physical inputs of the SAME face. -/
theorem PhysicalFaceSequence.parametrizedConverges
    {hI : DiscFaceInputs D J μ}
    {f : Floer.V2.StationaryBubbleAt D J μ a b z z}
    {d : PolygonDomain 1} {q : ℂ} {hq : q ∈ d.side (faceSideIndex f)}
    {v : FaceRep f}
    {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z}
    {c ε : ℕ → ℝ} (h : PhysicalFaceSequence hI f d hq v u c ε)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ParametrizedConverges D J ![a, b] (unaryInputs D a b z) z u
      (faceParametrized hI f d hq v) := by
  let bb := faceParametrized hI f d hq v
  let r := physicalFaceGauges f u d q c ε
  have hrootComp : bb.val.component 0 =
      .main 1 ![a, b] (unaryInputs D a b z) z d
        (stationaryFill D hI.markedStripData hI.closed z d) := rfl
  have hdiscComp : bb.val.component 1 = .disc (faceFibre f).1 v.val.map := rfl
  have ht₀ : sideTime (faceUpper f) = 0 ∨ sideTime (faceUpper f) = 1 := by
    cases hside : faceUpper f <;> simp [sideTime]
  have hcenter : ∀ n : ℕ, (stripCoordC d q).im = sideTime (faceUpper f) := by
    intro _
    rw [stripCoordC_im]
    have hqSurface := d.side_subset_surface (faceSideIndex f) hq
    calc
      (unaryStripCoordinate d q).2 =
          unaryTime d (unaryFullStripChart d (unaryStripCoordinate d q)) :=
        (unaryTime_fullStripChart d (unaryStripCoordinate_mem d hqSurface)).symm
      _ = unaryTime d q := congrArg (unaryTime d) (unaryStripChart_coordinate d hqSurface)
      _ = sideTime (faceUpper f) := unaryTime_of_mem_sideIndex hq
  have hflag : (1 : ℂ) ∈ nodeFlags bb 1 :=
    one_mem_nodeFlags_discBuilding (faceData_valid hI f d hq v) rfl
  have hmap : ∀ w, AllChartMapConverges (I := I)
      (fun n p ↦ p.elim ((u n).val.2.solution.toFun 0) (u n).val.2.solution.toFun)
      ((bb.val.component w).map D J) (r w) (buildingLocus D J bb w) := by
    intro w
    fin_cases w
    · exact puncturedVertexMapClause D J ![a, b] (unaryInputs D a b z) z u bb 0
        ![a, b] (unaryInputs D a b z) z d _ hrootComp c {stripCoordC d q}
        (root_node_avoid hI f d hq v) h.root_jets
    · exact allChartMapConverges_of_physicalDiscJets D J (hI.markedStripData a b)
        u c ε (fun _ ↦ stripCoordC d q) ht₀ hcenter hε hε0 (faceHalfPlaneMap f v)
        h.disc_jets bb 1 hdiscComp
        (fun p hp ↦ by
          dsimp only [faceHalfPlaneMap]
          rw [discToUpper_cayley hp.2])
        hflag
  have hgauge : GaugeClauses D J ![a, b] (unaryInputs D a b z) z u bb r := by
    apply faceData_gaugeClauses hI f d hq v u c
      (fun n ↦ c n + (stripCoordC d q).re) (fun n ↦ Real.pi * ε n)
      (fun n ↦ mul_pos Real.pi_pos (hε n))
      (by simpa using hε0.const_mul Real.pi)
    simpa only [add_sub_cancel_left, stripCoordC_re] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (unaryStripCoordinate d q).1) atTop
        (𝓝 (unaryStripCoordinate d q).1))
  have hsmooth : ∀ w, SmoothClauseAt D J bb w
      (fun n ↦ (u n).val.2.solution.toFun) (r w) :=
    fun w ↦ smoothClauseAt_of_allChartMapConverges D J bb w _ _ (hmap w)
  have henergy : Tendsto (fun n ↦ (u n).val.2.solution.energy) atTop (𝓝 (bb.energy D J)) := by
    rw [show bb.energy D J = v.val.map.val.area form from faceParametrized_energy hI f d hq v]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.exact_energy] with n hn
    exact hn.symm
  have hclass : ∀ᶠ n in atTop,
      D.configurationClass ![a, b] (unaryInputs D a b z) z (u n) = bb.class D J := by
    rw [show bb.class D J = JainFirst.PolygonClass.disc (X := TopCat.of M) L
      (faceFibre f).1 (faceFibre f).2.2.1.val from faceParametrized_class hI f d hq v]
    exact h.original_class
  exact (parametrizedConverges_iff_gaugeClauses D J ![a, b] (unaryInputs D a b z) z u bb).2
    ⟨r, hmap, hgauge, hsmooth, h.equations, henergy, hclass⟩

/-- The resulting full limit is the already assigned building of the SAME
face. The quotient witness retains its supplied domain, node and normalized
marked disc; `faceData_mk` identifies it with the original assignment. -/
theorem PhysicalFaceSequence.fullConverges
    {hI : DiscFaceInputs D J μ}
    {f : Floer.V2.StationaryBubbleAt D J μ a b z z}
    {d : PolygonDomain 1} {q : ℂ} {hq : q ∈ d.side (faceSideIndex f)}
    {v : FaceRep f}
    {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z}
    {c ε : ℕ → ℝ} (h : PhysicalFaceSequence hI f d hq v u c ε)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f) :=
  ⟨faceParametrized hI f d hq v, faceData_mk hI f d hq v, h.parametrizedConverges hε hε0⟩

end JainFirst.Unconditional.DiscRawFullConvergence
