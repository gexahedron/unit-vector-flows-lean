module

public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Native.BlockG2Classes
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.BlockG2Classes
import all JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.StripClass
import all JainFirst.Floer.Strip
import all JainFirst.StripRelativeClass
import all JainFirst.StripRelativeClassSquare
import all JainFirst.StripCapsHomotopy
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all Mathlib.Logic.Equiv.Defs

/-!
# Area normalization on the integral labelled class of an actual block strip

The cap theorem applies to the common-model support atlases. The native compactification
uses a different time coordinate from the cap theorem; an endpoint-preserving continuous
reparametrization identifies their labelled square classes. Both labels remain separate.
No Fredholm index or energy-index difference is assumed in this normalization.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev twoLabels (t : ℝ) := Native.BlockG2.labels t

@[instance_reducible] private def twoLabelCharts (t : ℝ) :
    (j : Fin 2) → ChartedSpace (Fin 3 → ℝ) (twoLabels t j) :=
  Fin.cases (lowerSupportCharts t) (Fin.cases upperSupportCharts (fun i ↦ Fin.elim0 i))

private theorem twoLabel_manifold (t : ℝ) (j : Fin 2) :
    letI := twoLabelCharts t j
    IsManifold UpperModel ∞ (twoLabels t j) := by
  fin_cases j
  · exact lowerSupport_isManifold t
  · exact upperSupport_isManifold

private theorem twoLabel_compact (t : ℝ) (j : Fin 2) : CompactSpace (twoLabels t j) := by
  fin_cases j
  · exact lowerSupport_compactSpace t
  · exact upperSupport_compactSpace

private theorem twoLabel_lagrangian (t : ℝ) (j : Fin 2) :
    letI := twoLabelCharts t j
    blockNondegenerate.IsLagrangianEmbedding UpperModel
      (Subtype.val : twoLabels t j → (Fin 3 → UnitSphere)) := by
  fin_cases j
  · exact lowerSupport_lagrangian t
  · exact upperSupport_lagrangian

private theorem parameter_compactification :
    ∃ v : C(EReal × Icc (0 : ℝ) 1, ChordInterval),
      (∀ s : ℝ, ∀ r, v (s, r) = stripParameter s) ∧
        (∀ r, v (⊥, r) = chordStart) ∧ (∀ r, v (⊤, r) = chordFinish) := by
  exact exists_continuous_stripCompactification
    (Native.Gluing.continuous_stripParameter.comp continuous_fst).continuousOn
    (stripParameter_tendsto_atBot.tendstoUniformlyOn_const _)
    (stripParameter_tendsto_atTop.tendstoUniformlyOn_const _)

private def extendedParameter : C(EReal, ChordInterval) :=
  parameter_compactification.choose.comp
    ⟨fun e ↦ (e, 0), continuous_id.prodMk continuous_const⟩

private theorem extendedParameter_coe (s : ℝ) :
    extendedParameter (s : EReal) = stripParameter s :=
  parameter_compactification.choose_spec.1 s 0

private theorem extendedParameter_bot : extendedParameter ⊥ = chordStart :=
  parameter_compactification.choose_spec.2.1 0

private theorem extendedParameter_top : extendedParameter ⊤ = chordFinish :=
  parameter_compactification.choose_spec.2.2 0

variable {t : ℝ} {input output : Chord t}

private def stripCompactification (u : NativeInterface.Strip input output) :
    C(EReal × Icc (0 : ℝ) 1, Fin 3 → UnitSphere) :=
  u.map.comp (extendedParameter.prodMap (ContinuousMap.id _))

private theorem stripMap_on_interval
    (f : C(ChordInterval × ChordInterval, Fin 3 → UnitSphere))
    (s : ℝ) (r : ChordInterval) :
    stripMap f (s, r) = f (stripParameter s, r) := by
  rw [stripMap, show chordParameter (r : ℝ) = r from projIcc_of_mem zero_le_one r.property]

private theorem stripCompactification_coe (u : NativeInterface.Strip input output)
    (s : ℝ) (r : Icc (0 : ℝ) 1) :
    stripCompactification u (s, r) = stripMap u.map (s, r) := by
  simp only [stripCompactification, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
    Prod.map_apply, extendedParameter_coe, ContinuousMap.id_apply]
  rw [stripMap_on_interval]

private theorem stripCompactification_bot (u : NativeInterface.Strip input output)
    (r : Icc (0 : ℝ) 1) :
    stripCompactification u (⊥, r) = output.val chordStart := by
  change u.map (extendedParameter ⊥, r) = _
  rw [extendedParameter_bot, u.atOutput]
  exact Native.Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian output r

private theorem stripCompactification_top (u : NativeInterface.Strip input output)
    (r : Icc (0 : ℝ) 1) :
    stripCompactification u (⊤, r) = input.val chordStart := by
  change u.map (extendedParameter ⊤, r) = _
  rw [extendedParameter_top, u.atInput]
  exact Native.Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian input r

private theorem stripCompactification_lower (u : NativeInterface.Strip input output) (e : EReal) :
    stripCompactification u (e, 0) ∈ twoLabels t 0 := u.atLower _

private theorem stripCompactification_upper (u : NativeInterface.Strip input output) (e : EReal) :
    stripCompactification u (e, 1) ∈ twoLabels t 1 := u.atUpper _

private theorem stripMap_lower (u : NativeInterface.Strip input output) (s : ℝ) :
    stripMap u.map (s, 0) ∈ twoLabels t 0 := by
  change stripMap u.map (s, 0) ∈ TiltedTorus.vertexTorus t
  simpa only [stripMap, chordParameter, projIcc_left, chordStart] using
    u.atLower (stripParameter s)

private theorem stripMap_upper (u : NativeInterface.Strip input output) (s : ℝ) :
    stripMap u.map (s, 1) ∈ twoLabels t 1 := by
  change stripMap u.map (s, 1) ∈ trine
  simpa only [stripMap, chordParameter, projIcc_right, chordFinish] using
    u.atUpper (stripParameter s)

private theorem compactStripClass_eq_nativeSquare (u : NativeInterface.Strip input output) :
    compactStripClass (stripCompactification u) (stripCompactification_bot u)
      (stripCompactification_top u) (stripCompactification_lower u)
        (stripCompactification_upper u) = (Native.BlockG2.nativeSquare u).polygonClass := by
  let α := extendedParameter.comp stripEndParam
  have hα₀ : α 0 = 0 := by
    simp only [α, ContinuousMap.comp_apply, stripEndParam_zero, extendedParameter_bot]
    rfl
  have hα₁ : α 1 = 1 := by
    simp only [α, ContinuousMap.comp_apply, stripEndParam_one, extendedParameter_top]
    rfl
  have he : compactStripSquare (stripCompactification u) (stripCompactification_bot u)
      (stripCompactification_top u) (stripCompactification_lower u)
        (stripCompactification_upper u) =
      (Native.BlockG2.nativeSquare u).reparam α (ContinuousMap.id _) hα₀ hα₁ rfl rfl := by
    apply Native.BlockG2.square_ext
    rfl
  rw [compactStripClass, he]
  exact ((Native.BlockG2.nativeSquare u).labelledHomotopic_reparam α
    (ContinuousMap.id _) hα₀ hα₁ rfl rfl).polygonClass_eq.symm

private theorem classUnrelabel_mapsTo (t : ℝ) (b : Bool) :
    MapsTo (TopCat.ofHom (ContinuousMap.id (Fin 3 → UnitSphere)))
      (stripLabels (TiltedTorus.vertexTorus t) trine b)
      (twoLabels t (finTwoEquiv.symm b)) := by
  intro y hy
  change y ∈ stripLabels (TiltedTorus.vertexTorus t) trine (finTwoEquiv (finTwoEquiv.symm b))
  rwa [Equiv.apply_symm_apply]

private def classUnrelabel (t : ℝ) :
    PolygonClass (TopCat.of (Fin 3 → UnitSphere))
        (stripLabels (TiltedTorus.vertexTorus t) trine) ⟶
      PolygonClass (TopCat.of (Fin 3 → UnitSphere)) (twoLabels t) :=
  PolygonClass.map (stripLabels (TiltedTorus.vertexTorus t) trine) (twoLabels t)
    (X := TopCat.of (Fin 3 → UnitSphere)) (Y := TopCat.of (Fin 3 → UnitSphere))
    (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv.symm (classUnrelabel_mapsTo t)

private theorem native_simplex_chain {M : Type} [TopologicalSpace M] {n : ℕ}
    (f : C(StdSimplex ℝ (Fin (n + 1)), M)) :
    Floer.simplexChain f = squareSimplexChain (X := TopCat.of M) f := rfl

private theorem classUnrelabel_strip (u : NativeInterface.Strip input output) :
    classUnrelabel t u.polygonClass = (Native.BlockG2.nativeSquare u).polygonClass := by
  unfold classUnrelabel Strip.polygonClass LabelledSquare.polygonClass
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side, PolygonClass.labelledMap_side]
  have hid₀ : PolygonClass.labelRestriction
      (stripLabels (TiltedTorus.vertexTorus t) trine) (twoLabels t)
      (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv.symm (classUnrelabel_mapsTo t) false =
        𝟙 (TopCat.of (TiltedTorus.vertexTorus t)) := by
    ext
    rfl
  have hid₁ : PolygonClass.labelRestriction
      (stripLabels (TiltedTorus.vertexTorus t) trine) (twoLabels t)
      (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv.symm (classUnrelabel_mapsTo t) true =
        𝟙 (TopCat.of (trine : Set (Fin 3 → UnitSphere))) := by
    ext
    rfl
  simp only [native_simplex_chain, hid₀, hid₁, chainComplexMap_squareSimplexChain]
  rfl

/-- Additive symplectic area on the actual integral two-label class, with labels reindexed
by the canonical bijection rather than merged. The support atlases are genuine inclusions. -/
def blockClassArea (t : ℝ) : Native.BlockG.StripRelativeClass t →ₗ[ℤ] ℝ := by
  letI := twoLabelCharts t
  letI := twoLabel_manifold t
  letI := twoLabel_compact t
  exact (PolygonClass.areaEvaluation (twoLabels t) (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    (fun j ↦ (twoLabel_lagrangian t j).isSmoothEmbedding.contMDiff)
    (fun j ↦ mpullback_eq_zero_of_isLagrangianEmbedding' blockNondegenerate
      (twoLabel_lagrangian t j))).comp (classUnrelabel t).hom

/-- The native block energy is exactly the area of its actual integral labelled class. -/
theorem strip_energy_eq_classArea (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (u : NativeInterface.Strip input output) :
    u.energy = blockClassArea t u.polygonClass := by
  let := twoLabelCharts t
  let := twoLabel_manifold t
  let := twoLabel_compact t
  have hsmooth := u.smooth
  have hph := strip_isPseudoholomorphicOn u
  rw [closedStrip_eq_prod] at hsmooth hph
  have h := stripMetricEnergy_toReal_eq_areaEvaluation_of_finiteEnergy
    (I' := UpperModel) (L := twoLabels t)
    (sphereProductForm_isSymplectic (Fin 3)) (productStructure_compatible (Fin 3))
    (twoLabel_lagrangian t) (block_supports_transverse ht0 ht) hsmooth
    hph (stripMap_lower u) (stripMap_upper u)
    (strip_metricEnergy_ne_top u) (stripCompactification u)
    (stripCompactification_coe u) (stripCompactification_bot u)
    (stripCompactification_top u) (stripCompactification_lower u)
    (stripCompactification_upper u)
  rw [strip_metricEnergy_eq, ENNReal.toReal_ofReal u.energy_nonneg,
    compactStripClass_eq_nativeSquare] at h
  simpa only [blockClassArea, LinearMap.comp_apply, classUnrelabel_strip] using h

/-- Equality of actual integral labelled classes forces equality of native block energies. -/
theorem strip_energy_eq_of_class_eq (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (u : NativeInterface.Strip input output) {input' output' : Chord t}
    (v : NativeInterface.Strip input' output') (hclass : u.polygonClass = v.polygonClass) :
    u.energy = v.energy := by
  rw [strip_energy_eq_classArea ht0 ht u, strip_energy_eq_classArea ht0 ht v, hclass]

/-- A fixed actual class gives its own finite energy bound. This is not an index-window bound. -/
theorem strip_energy_bound_in_class (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (B : Native.BlockG.StripRelativeClass t) (u : NativeInterface.Strip input output)
    (hclass : u.polygonClass = B) : u.energy ≤ blockClassArea t B := by
  rw [strip_energy_eq_classArea ht0 ht u, hclass]

end JainFirst.Native.Slice.Block
