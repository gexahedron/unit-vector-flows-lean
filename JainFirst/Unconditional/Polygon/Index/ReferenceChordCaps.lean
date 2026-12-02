module

public import JainFirst.Unconditional.Polygon.Caps.CapPath
public import JainFirst.Unconditional.Polygon.Caps.CapOrientation
public import JainFirst.Unconditional.Polygon.Index.CapNormalization
import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.FibreConjugation
import JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.Floer.GeometricCounts

/-!
# Chord caps in the physical tangent space

A single graph cap can be used at every realization of a chord. The differentials
of chord charts carry its planes to the literal cap planes and preserve the cap
index. All input cap indices are measured on one fixed host and at one depth.
-/

public noncomputable section

open Manifold Set TauCeti JainFirst.DiscSobolev
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre
open MarkedAffineSplice AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (X Y : Option V2.Label)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "L" => V2.decoratedLabels G
local notation "M" => (Dart E → UnitSphere)
local notation "F" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- The differentials of two charts at the same chord identify the transverse
end planes together with their complex structures. -/
theorem chordEndChartEquiv_spec
    (pair : StripData (I := Iₛ) σ)
    (hH : pair.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (g : HamiltonianChord pair (L X) (L Y))
    (ψ ψ' : PartialDiffeomorph Iₛ 𝓘(ℝ, F) M F ∞)
    (hg : g.val chordStart ∈ ψ.source) (hg' : g.val chordStart ∈ ψ'.source)
    (c c' : StripTransverseModel F)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane)
    (h₀' : ψ'.toOpenPartialHomeomorph.IsImage (L X) c'.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' (L Y)) c.upperPlane)
    (h₁' : ψ'.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' (L Y)) c'.upperPlane)
    (hJ : (J₀).chartPushforward ψ.toOpenPartialHomeomorph (ψ (g.val chordStart)) = c.principal 0)
    (hJ' : (J₀).chartPushforward ψ'.toOpenPartialHomeomorph (ψ' (g.val chordStart)) = c'.principal 0) :
    let T := (partialChartFrame ψ (g.val chordStart) hg).symm.trans
      (partialChartFrame ψ' (g.val chordStart) hg')
    (∀ w, T (c.principal 0 w) = c'.principal 0 (T w)) ∧
      c.lowerPlane.map T.toLinearMap = c'.lowerPlane ∧
      c.upperPlane.map T.toLinearMap = c'.upperPlane := by
  let A := partialChartFrame ψ (g.val chordStart) hg
  let A' := partialChartFrame ψ' (g.val chordStart) hg'
  let T := A.symm.trans A'
  have hT : T.toLinearMap ∘ₗ (partialChartFrame ψ (g.val chordStart) hg).toLinearMap =
      (partialChartFrame ψ' (g.val chordStart) hg').toLinearMap := by
    apply LinearMap.ext
    intro w
    change A' (A.symm (A w)) = A' w
    rw [A.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have e := partialChartFrame_structure (J₀) ψ hg (A.symm w)
    have e' := partialChartFrame_structure (J₀) ψ' hg' (A.symm w)
    rw [hJ] at e
    rw [hJ'] at e'
    change A ((J₀).toEndomorphism (g.val chordStart) (A.symm w)) =
      c.principal 0 (A (A.symm w)) at e
    rw [A.apply_symm_apply] at e
    change A' (A.symm (c.principal 0 w)) = c'.principal 0 (A' (A.symm w))
    rw [← e, A.symm_apply_apply]
    exact e'
  · have hL := range_braneLowerDiff G φ pair hH g ψ hg h₀
    have hL' := range_braneLowerDiff G φ pair hH g ψ' hg' h₀'
    change c.lowerPlane.map T.toLinearMap = c'.lowerPlane
    rw [← hL, ← hL', ← LinearMap.range_comp]
    simp only [braneLowerDiff, ← LinearMap.comp_assoc, hT]
  · have hU := range_braneUpperDiff G φ pair hH g ψ hg h₁
    have hU' := range_braneUpperDiff G φ pair hH g ψ' hg' h₁'
    change c.upperPlane.map T.toLinearMap = c'.upperPlane
    rw [← hU, ← hU', ← LinearMap.range_comp]
    simp only [braneUpperDiff, ← LinearMap.comp_assoc, hT]

/-- A chart model for a chord, including the weighted interval used by the
one-ended cap comparison. -/
structure ChordCapModel (pair : StripData (I := Iₛ) σ)
    (g : HamiltonianChord pair (L X) (L Y)) where
  chart : PartialDiffeomorph Iₛ 𝓘(ℝ, F) M F ∞
  mem_source : g.val chordStart ∈ chart.source
  model : StripTransverseModel F
  centred : chart (g.val chordStart) = 0
  lower : chart.toOpenPartialHomeomorph.IsImage (L X) model.lowerPlane
  upper : chart.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' (L Y)) model.upperPlane
  principal : (J₀).chartPushforward chart.toOpenPartialHomeomorph 0 = model.principal 0
  invertible : ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
    (pairOperator model.complexStructure model.lowerPlane model.upperPlane ν).IsInvertible

/-- The fixed normalization of a height chord. Its derivative is the model cast
at the physical chord start. -/
@[expose] def referenceChordCapModel
    (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)) :
    ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g := by
  let h := selectedWeight_endModels G φ X Y g
  let ψ := Classical.choose h
  let hψ := Classical.choose_spec h
  let hp := Classical.choose hψ
  let hout := Classical.choose_spec hψ
  let c := Classical.choose hout
  have hc := Classical.choose_spec hout
  exact ⟨ψ, hp, c, hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2⟩

/-- The selected reference chart differential is the physical tangent cast. -/
theorem referenceChordCapModel_frame
    (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)) :
    let r := referenceChordCapModel G φ X Y g
    partialChartFrame r.chart (g.val chordStart) r.mem_source =
      tangentSpaceCastModel Iₛ (g.val chordStart) := by
  let h := selectedWeight_endModels G φ X Y g
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1

/-- The graph cap determined by the two actual tangent planes of the chord. -/
def ChordCapModel.graphCap
    {G' : Graph V E} {φ' : ∀ v, Fin 3 ≃ G'.Incident v} {a b : Option V2.Label}
    {P : StripData (I := Iₛ) σ} {g : HamiltonianChord P (V2.decoratedLabels G' a) (V2.decoratedLabels G' b)}
    (m : ChordCapModel G' φ' a b P g) :
    CapPath m.model.form m.model.complexStructure m.model.lowerPlane m.model.upperPlane := by
  exact graphCapPath m.model.compatible m.model.lowerLagrangian m.model.upperLagrangian m.model.transverse

/-- The actual input cap in this model, hosted on the fixed normalized triangle. -/
def ChordCapModel.index
    {G' : Graph V E} {φ' : ∀ v, Fin 3 ≃ G'.Incident v} {X' Y' : Option V2.Label}
    {P : StripData (I := Iₛ) σ} {g : HamiltonianChord P (V2.decoratedLabels G' X') (V2.decoratedLabels G' Y')}
    (m : ChordCapModel G' φ' X' Y' P g) : ℤ :=
  (inCap (harmonicAffineEndRadii normalizedTriangle le_rfl) (ChordCapModel.graphCap m)
    (firstInput (by decide)) 3 (selectedWeight G' φ')).index

/-- All host and depth choices give the same graph cap index. -/
theorem ChordCapModel.inCap_index_eq
    {G' : Graph V E} {φ' : ∀ v, Fin 3 ≃ G'.Incident v} {X' Y' : Option V2.Label}
    {P : StripData (I := Iₛ) σ} {g : HamiltonianChord P (V2.decoratedLabels G' X') (V2.decoratedLabels G' Y')}
    (m : ChordCapModel G' φ' X' Y' P g)
    {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn) (i : Fin (n + 1))
    {l : ℝ} (hl : 3 ≤ l) :
    (inCap R (ChordCapModel.graphCap m) i l (selectedWeight G' φ')).index = (ChordCapModel.index m) := by
  let S := harmonicAffineEndRadii normalizedTriangle le_rfl
  have hδ := selectedWeight_pos G' φ'
  obtain ⟨ε, hε, hInv⟩ := m.invertible
  obtain ⟨A, hA⟩ := exists_complexEquiv (capJ m.model.complexStructure)
    (capJ_mul_self F m.model.complexStructure) finrank_selectedFibre
  exact (inCap_index_eq_of_host R S (ChordCapModel.graphCap m) i (firstInput (by decide)) l _).trans
    (inCap_index_eq_of_depth S m.model.compatible finrank_selectedFibre A hA
      m.model.lowerLagrangian m.model.upperLagrangian m.model.transverse (ChordCapModel.graphCap m)
      hl le_rfl hδ.le (hInv _ (by rwa [abs_of_pos hδ])))

/-- The reference height chart also models the chord of any strip data with
the same Hamiltonian. -/
def ChordCapModel.referenceOfSameHamiltonian
    {G' : Graph V E} {φ' : ∀ v, Fin 3 ≃ G'.Incident v} {X' Y' : Option V2.Label}
    {P : StripData (I := Iₛ) σ} {g : HamiltonianChord P (V2.decoratedLabels G' X') (V2.decoratedLabels G' Y')}
    (hH : P.hamiltonian = (roundGraphHeightPairData G' φ' X' Y').hamiltonian) :
    ChordCapModel G' φ' X' Y' P g := by
  let r := referenceChordCapModel G' φ' X' Y' (roundGraphHeightChordOfSameHamiltonian G' φ' X' Y' P hH g)
  refine ⟨r.chart, r.mem_source, r.model, r.centred, r.lower, ?_, r.principal, r.invertible⟩
  have hf := funext (chordFlow_congr_hamiltonian' P (roundGraphHeightPairData G' φ' X' Y') hH 0 1)
  rw [hf]
  exact r.upper

/-- The chart comparison preserves the integer cap index on the fixed host. -/
theorem ChordCapModel.index_eq
    {G' : Graph V E} {φ' : ∀ v, Fin 3 ≃ G'.Incident v} {X' Y' : Option V2.Label}
    {P : StripData (I := Iₛ) σ} {g : HamiltonianChord P (V2.decoratedLabels G' X') (V2.decoratedLabels G' Y')}
    (hH : P.hamiltonian = (roundGraphHeightPairData G' φ' X' Y').hamiltonian)
    (m m' : ChordCapModel G' φ' X' Y' P g) : (ChordCapModel.index m) = (ChordCapModel.index m') := by
  let T := (partialChartFrame m.chart (g.val chordStart) m.mem_source).symm.trans
    (partialChartFrame m'.chart (g.val chordStart) m'.mem_source)
  have hm : (J₀).chartPushforward m.chart.toOpenPartialHomeomorph (m.chart (g.val chordStart)) =
      m.model.principal 0 := by
    exact (congrArg ((J₀).chartPushforward m.chart.toOpenPartialHomeomorph) m.centred).trans m.principal
  have hm' : (J₀).chartPushforward m'.chart.toOpenPartialHomeomorph (m'.chart (g.val chordStart)) =
      m'.model.principal 0 := by
    exact (congrArg ((J₀).chartPushforward m'.chart.toOpenPartialHomeomorph) m'.centred).trans m'.principal
  obtain ⟨hJ, h₀, h₁⟩ := chordEndChartEquiv_spec G' φ' X' Y' P hH g
    m.chart m'.chart m.mem_source m'.mem_source m.model m'.model m.lower m'.lower
    m.upper m'.upper hm hm'
  have hc : ∀ w, T (capJ m.model.complexStructure w) = capJ m'.model.complexStructure (T w) := hJ
  have hγ (x : ℝ) : (ChordCapModel.graphCap m').plane x = ((ChordCapModel.graphCap m).plane x).map T.toLinearMap :=
    (graphCapPath_plane_map m.model.compatible m.model.lowerLagrangian m.model.upperLagrangian
      m.model.transverse m'.model.compatible m'.model.lowerLagrangian m'.model.upperLagrangian
      m'.model.transverse T hc h₀ h₁ x).symm
  exact (inputCap_fibre_transport (harmonicAffineEndRadii normalizedTriangle le_rfl)
    (ChordCapModel.graphCap m) (ChordCapModel.graphCap m') T hc hγ (firstInput (by decide)) 3 (selectedWeight G' φ')).2

/-- The selected height chord has the same path under any chart model that
uses the actual pair Hamiltonian. -/
theorem referenceChordCap_index_congr
    (pair pair' : StripData (I := Iₛ) σ)
    (hH : pair.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hH' : pair'.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (g : HamiltonianChord pair (L X) (L Y)) (g' : HamiltonianChord pair' (L X) (L Y))
    (h : g.val = g'.val) :
    (referenceChordCapModel G φ X Y (roundGraphHeightChordOfSameHamiltonian G φ X Y pair hH g)).index =
      (referenceChordCapModel G φ X Y
        (roundGraphHeightChordOfSameHamiltonian G φ X Y pair' hH' g')).index :=
  congrArg (fun q ↦ (referenceChordCapModel G φ X Y q).index)
    (Subtype.ext (show (roundGraphHeightChordOfSameHamiltonian G φ X Y pair hH g).val =
      (roundGraphHeightChordOfSameHamiltonian G φ X Y pair' hH' g').val from h))

/-- The input cap index attached to a selected generator. -/
def selectedReferenceCapIndex (a : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators X Y) : ℤ :=
  let pair := (selectedGeometry G φ a).pairData X Y
  have hH : pair.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian := by
    change ((selectedGeometry G φ a).pairData X Y).hamiltonian = _
    rw [selectedGeometry_pairData]
    exact selectedPair_hamiltonian G φ X Y
  (referenceChordCapModel G φ X Y (roundGraphHeightChordOfSameHamiltonian G φ X Y pair hH g)).index

section Selected

variable {a : V5.Native.HamiltonianSeedParameters} {n : ℕ} {hn : 2 ≤ n}
  {X : Fin (n + 1) → Option V2.Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (selectedPair G φ) J₀
  (JainFirst.Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ)
local notation "XL" i:max => Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i

/-- The actual end model with its native chart, as used in polygon excision. -/
@[expose] def selectedChordCapModel (m : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    ChordCapModel G φ (XL i) (XU i) (FloerGeometry.stripDataAtEnd (Base) X i)
      (selectedEndChord m i) := by
  have h := selectedEndChord_spec m i
  exact ⟨selectedEndChart m i, h.1, (selectedEndModel m i).c, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, selectedEndModel_invertible_interval m i⟩

/-- The graph cap in the selected centre has the fixed integer index of the
underlying height chord, including at the output when read as an input cap. -/
theorem selectedChordCap_index (m : SelectedLocalModel G φ a hn X d₀ x z u)
    (i j : Fin (n + 1)) {l : ℝ} (hl : 3 ≤ l) :
    (inCap (harmonicAffineEndRadii d₀.val hn) (ChordCapModel.graphCap (selectedChordCapModel G φ m i))
      j l (selectedWeight G φ)).index =
      (referenceChordCapModel G φ (XL i) (XU i)
        (roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i)
          (FloerGeometry.stripDataAtEnd (Base) X i) (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i)
          (selectedEndChord m i))).index :=
  ((selectedChordCapModel G φ m i).inCap_index_eq (harmonicAffineEndRadii d₀.val hn) j hl).trans
    ((selectedChordCapModel G φ m i).index_eq (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i)
      (ChordCapModel.referenceOfSameHamiltonian (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i)))

/-- The integer comparison for a selected centre, with one cap index per
actual generator and the Maslov index of its graph-capped boundary. -/
theorem centreDerivative_index_eq_graphCapMaslov
    (m : SelectedLocalModel G φ a hn X d₀ x z u) {l : ℝ} (cut : ExcisionCut m l) :
    let γ (i : Fin (n + 1)) : CapPath (selectedEndModel m i).c.form
      (selectedEndModel m i).c.complexStructure (selectedEndModel m i).c.lowerPlane
      (selectedEndModel m i).c.upperPlane := ChordCapModel.graphCap (selectedChordCapModel G φ m i)
    m.centreDerivative.index = (excisionLoop m ⟨capPathReverse (γ 0), fun j ↦ γ j.succ⟩ cut).maslovIndex +
      selectedReferenceCapIndex G φ (X 0) (X (Fin.last n)) a z -
      ∑ j : Fin n, selectedReferenceCapIndex G φ (X j.castSucc) (X j.succ) a (x j) := by
  let γ (i : Fin (n + 1)) : CapPath (selectedEndModel m i).c.form
      (selectedEndModel m i).c.complexStructure (selectedEndModel m i).c.lowerPlane
      (selectedEndModel m i).c.upperPlane := ChordCapModel.graphCap (selectedChordCapModel G φ m i)
  have hl : 3 ≤ l := by linarith [cut.five_lt_L]
  have hOut : (inCap (harmonicAffineEndRadii d₀.val hn) (γ 0)
      (firstInput (by omega)) l (selectedWeight G φ)).index =
      selectedReferenceCapIndex G φ (X 0) (X (Fin.last n)) a z := by
    refine (selectedChordCap_index G φ m 0 (firstInput (by omega)) hl).trans ?_
    unfold selectedReferenceCapIndex
    exact referenceChordCap_index_congr G φ (X 0) (X (Fin.last n)) _ _ _ _ _ _
      (selectedEndChord_endPaths m 0).symm
  have hIn (j : Fin n) : (selectedInputCapOperator m j.succ l (γ j.succ)).index =
      selectedReferenceCapIndex G φ (X j.castSucc) (X j.succ) a (x j) := by
    rw [selectedInputCapOperator_eq_inCap]
    refine (selectedChordCap_index G φ m j.succ j.succ hl).trans ?_
    unfold selectedReferenceCapIndex
    exact referenceChordCap_index_congr G φ (X j.castSucc) (X j.succ) _ _ _ _ _ _
      (selectedEndChord_endPaths m j.succ).symm
  dsimp only
  rw [centreDerivative_index_eq_maslov_add_capOutput_sub_capInputs m (γ 0) (fun j ↦ γ j.succ) cut,
    hOut]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hIn j

end Selected

end JainFirst.Unconditional.Polygon.Index
