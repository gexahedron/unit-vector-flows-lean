module

public import JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate
public import JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeLabelEquiv

/-! A native spectral cap for the round base datum at fixed local height.
The generic spectral constructor is applied in the original graph
fibre, so the coercivity certificate uses the dart supremum norm. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 GraphCoefficients TrineAmbient NativeInterface.V2
open TrineReindex NativeTorusWeights JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "DartF" => Dart E
local notation "σ" => sphereProductForm (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

/-- Literal graph vertex-product datum of the reference local height. -/
def baseStageReferenceData (ε : ℝ) : StripData σ :=
  vertexProductStripData G φ (fun _ ↦ heightData ε)

local notation "P₀" => baseStageReferenceData G φ

/-- Finiteness of the original reference chord carrier, not a finite sample. -/
theorem finite_baseStageReferenceChords {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    Finite (mixedStageChord G (P₀ ε) (∅ : Finset E)) := by
  exact @finite_nativeBase_chords V E _ _ G φ (fun _ ↦ heightData ε) (P₀ ε) 0
    (fun t x ↦ by
      change (vertexProductStripData G φ (fun _ ↦ heightData ε)).hamiltonian (t,x) = _
      rw [vertexProductStripData_hamiltonian, zero_add])
    (fun _ ↦ Finite.of_equiv _
      ((prescribedHeightChordEquiv (heightData ε) ε (heightData_hamiltonian ε) hε hπ).trans
        nativeLabelChordEquiv))

/-- The generic native end theorem on a literal round base graph chord. -/
theorem exists_baseStageReference_endSpectral {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (g : mixedStageChord G (P₀ ε) (∅ : Finset E)) :
    ∃ gap, EndSpectralRealization (P₀ ε) B₀ B₁ (chordFlow (P₀ ε) 0) g gap := by
  have hn := vertexProduct_baseStage_nondegeneratePair G φ (heightData ε) ε
    (heightData_hamiltonian ε) hε hπ
  exact exists_endSpectralRealization_chordFlow (P₀ ε) hσ B₀ B₁
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support ∅) hn g

/-- A positive cap below all the graph's actual reference end gaps,
at the fixed local height and without a choice of perturbation or weight. -/
theorem exists_baseStageReference_spectralCap {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ m > (0 : ℝ), ∃ gap : mixedStageChord G (P₀ ε) (∅ : Finset E) → ℝ,
      ∀ g, m < gap g ∧ EndSpectralRealization (P₀ ε) B₀ B₁ (chordFlow (P₀ ε) 0) g (gap g) := by
  classical
  let Chords := mixedStageChord G (P₀ ε) (∅ : Finset E)
  have hinds (g : Chords) : ∃ gap, EndSpectralRealization (P₀ ε) B₀ B₁
      (chordFlow (P₀ ε) 0) g gap := exists_baseStageReference_endSpectral G φ hε hπ g
  choose gap hreal using hinds
  have hpos (g : Chords) : 0 < gap g := by
    obtain ⟨-, _, _, _, _, -, -, -, -, h⟩ := hreal g
    exact h.1
  let : Finite Chords := finite_baseStageReferenceChords G φ hε hπ
  let : Fintype Chords := Fintype.ofFinite Chords
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gap
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hpos q
    refine ⟨m / 2, half_pos hm, gap, fun g ↦ ⟨?_, hreal g⟩⟩
    exact (half_lt_self hm).trans_le (Finset.inf'_le gap (Finset.mem_univ g))
  · exact ⟨1, by norm_num, gap, fun g ↦ (h ⟨g, Finset.mem_univ g⟩).elim⟩

/-- Realizations are unchanged if the complete chord path, original flow
and complex structure along that path agree. In particular there is no
change of fibre norm or of the numerical gap. -/
theorem baseStage_endSpectral_transfer {A A₀ : StripData σ}
    (flow : chordFlow A 0 = chordFlow A₀ 0)
    (g : mixedStageChord G A (∅ : Finset E)) (g₀ : mixedStageChord G A₀ (∅ : Finset E))
    (hg : g.val = g₀.val)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, A.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) =
      A₀.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)))
    {gap : ℝ} (h : EndSpectralRealization A₀ B₀ B₁ (chordFlow A₀ 0) g₀ gap) :
    EndSpectralRealization A B₀ B₁ (chordFlow A 0) g gap := by
  rw [flow]
  obtain ⟨gv,gp⟩ := g
  obtain ⟨gv₀,gp₀⟩ := g₀
  change gv = gv₀ at hg
  subst gv₀
  unfold EndSpectralRealization at h ⊢
  obtain ⟨h1, frame, J, F₀, F₁, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1,frame,J,F₀,F₁,h2,fun t ht w ↦ ?_,h4,h5,h6⟩
  rw [hJ t ht]
  exact h3 t ht w

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : JainFirst.Analysis.HilbertParameters)

local notation "AA" => vertexProductStripData G φ (fun _ ↦ F.data a)
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The selected base Hamiltonian is literally the round reference one. -/
theorem baseStage_selected_hamiltonian_eq :
    (AA).hamiltonian = (P₀ ε).hamiltonian := by
  ext q
  rw [baseStageReferenceData, vertexProductStripData_hamiltonian, vertexProductStripData_hamiltonian]
  simp only [piData_hamiltonian, F.height, heightData_hamiltonian]

/-- Every selected base chord has its very same path as a reference chord. -/
def baseStageReferenceChord (g : mixedStageChord G AA (∅ : Finset E)) :
    mixedStageChord G (P₀ ε) (∅ : Finset E) :=
  ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [← baseStage_selected_hamiltonian_eq G φ F a]
    exact g.property.2.2.2 t ht⟩

/-- The complex structure agrees on every point of the complete actual
selected chord, since every trine factor is a protected height chord. -/
theorem baseStage_selected_chord_structure_eq (hε : 0 < ε) (hπ : ε < Real.pi)
    (g : mixedStageChord G AA (∅ : Finset E)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (AA).complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) =
      (P₀ ε).complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) := by
  let x := g.val (chordParameter t)
  have hHam : ∀ t x, (AA).hamiltonian (t,x) =
      0 + ∑ v : V, (piData (F.data a)).hamiltonian (t,blockRestrict e v x) := by
    intro t x
    rw [vertexProductStripData_hamiltonian,zero_add]
  apply ContinuousLinearMap.ext
  intro w
  funext d
  obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
  change (AA).complexStructure.tangentEndomorphism (t,x) w (e ⟨v,i⟩) =
    (vertexProductStripData G φ (fun _ ↦ heightData ε)).complexStructure.tangentEndomorphism
      (t,x) w (e ⟨v,i⟩)
  rw [vertexProductStripData_structure,vertexProductStripData_structure]
  let c := nativeLabelChordEquiv.symm (tupleChord (F.data a)
    (chordRestrict e (fun _ ↦ piData (F.data a)) AA hHam
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) v g))
  obtain ⟨k,hk⟩ := (prescribedHeightChord_bijective (F.data a) ε (F.height a) hε hπ).surjective c
  obtain ⟨U,_,hkU,hJ⟩ := F.roundEnds a k
  have hx : toTuple (blockRestrict e v x) ∈ U := by
    have hh := congrArg (fun c : HamiltonianChord (F.data a) globalTrine globalEquators ↦
      c.val (chordParameter t)) hk
    change globalArcEndPoint k.1 k.2 = toTuple (blockRestrict e v x) at hh
    exact hh ▸ hkU
  have hh (u : TangentSpace Iπ (blockRestrict e v x)) :
      (piData (F.data a)).complexStructure.tangentEndomorphism (t,blockRestrict e v x) u =
        (piData (heightData ε)).complexStructure.tangentEndomorphism (t,blockRestrict e v x) u := by
    apply (coordinateDiffeomorph.isInvertible_mfderiv (by simp)
      (x := blockRestrict e v x)).injective
    change mfderiv Iπ I₃ toTuple _ _ = mfderiv Iπ I₃ toTuple _ _
    rw [piData_structure,piData_structure,heightData_structure]
    exact hJ t ht _ hx _
  exact congrFun (hh (fun j ↦ w (e ⟨v,j⟩))) i

/-- At fixed local height the same native graph cap works for all later
choices of the local family and its parameter. This does not shrink any
already-selected analysis weight. -/
theorem exists_baseStage_spectralCap_before_localSelection
    {ε₀ : ℝ} (hε : 0 < ε₀) (hπ : ε₀ < Real.pi) :
    ∃ m > (0 : ℝ), ∀ (F₀ : TrineKleinHilbertHeightFamily ε₀)
      (a₀ : JainFirst.Analysis.HilbertParameters)
      (g : mixedStageChord G (vertexProductStripData G φ (fun _ ↦ F₀.data a₀)) (∅ : Finset E)),
      ∃ gap > m, EndSpectralRealization (vertexProductStripData G φ (fun _ ↦ F₀.data a₀))
        B₀ B₁ (chordFlow (vertexProductStripData G φ (fun _ ↦ F₀.data a₀)) 0) g gap := by
  obtain ⟨m,hm,gap,h⟩ := exists_baseStageReference_spectralCap G φ hε hπ
  refine ⟨m,hm,fun F₀ a₀ g ↦ ?_⟩
  let g₀ := baseStageReferenceChord G φ F₀ a₀ g
  refine ⟨gap g₀,(h g₀).1, baseStage_endSpectral_transfer G φ ?_ g g₀ rfl
    (baseStage_selected_chord_structure_eq G φ F₀ a₀ hε hπ g) (h g₀).2⟩
  funext t x
  unfold chordFlow chordVectorField
  rw [baseStage_selected_hamiltonian_eq G φ F₀ a₀]

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceData

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.finite_baseStageReferenceChords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.finite_baseStageReferenceChords

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_endSpectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_endSpectral

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_spectralCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_spectralCap

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_endSpectral_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_endSpectral_transfer

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_hamiltonian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_hamiltonian_eq

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceChord

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_chord_structure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_chord_structure_eq

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_spectralCap_before_localSelection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_spectralCap_before_localSelection
