module

public import JainFirst.Pairwise.NativeBaseStageRetainedComparison
public import JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# A base neck inverse cap before the original local selection

The empty-stage Hamiltonian and all of its full chords depend only on the
fixed local height.  Normalize the two actual branes at each of those
finitely many reference chords, and take one positive interval on which
their constant operators are invertible.  The same charts and models
then apply to every local perturbation, every ordinary member, and the
unchanged weight selected below this initial cap.

This is the normalized-model inverse required by the retained splice
construction.  Native spectral admissibility alone is not used as a
substitute for that operator statement.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open OrdinaryStageBase JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.RightInverse.Retained
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseRetainedInverseWeightExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Normalized base models on one interval fixed before the local family
and its parameter.  The complete original chord and the actual branes
are retained in every `NeckChart`. -/
def BaseModelWeightCap (ε cap : ℝ) : Prop :=
  0 < cap ∧ ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) (axes : Dart E → Vec3)
    (P : OrdinaryStageFamily G φ axes F aL)
    (g : mixedStageChord G (P.data ∅) ∅),
    ∃ N : NeckChart P ∅ g,
      ∀ δ : ℝ, |δ| < cap →
        (stripConstantPrincipal (N.model.principal 0) δ N.model.planes 4).IsInvertible

/-- The actual finite reference carrier gives a positive common interval
for the normalized base end operators, before any perturbation is chosen. -/
theorem exists_baseModelWeightCap {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ cap : ℝ, BaseModelWeightCap G φ ε cap := by
  classical
  let A := baseStageReferenceData G φ ε
  let Chords := mixedStageChord G A (∅ : Finset E)
  have hnd : NondegeneratePair
      (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
      (I₁ := nativeStageModel (∅ : Finset E)) A
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow A 0) :=
    vertexProduct_baseStage_nondegeneratePair G φ (TrineAmbient.heightData ε) ε
      (TrineAmbient.heightData_hamiltonian ε) hε hπ
  have hModels (g : Chords) : ∃ η > (0 : ℝ),
      ∃ (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
          𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
          (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
        (c : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))),
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' edgeStage (∅ : Finset E))
          c.upperPlane ∧
        (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
          c.principal 0 ∧
        ∀ δ : ℝ, |δ| < η →
          (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible := by
    obtain ⟨ψ, hx, Q₀, Q₁, hzero, hFrame, hQ₀, hQ₁⟩ :=
      exists_normalized_mixedStageChordChart G φ hnd g
    obtain ⟨hcomp, hL₀, hL₁, hJ⟩ :=
      mixedStage_normalizedChart_complementaryLagrangians G φ hnd g ψ hx hFrame hQ₀ hQ₁
    let c : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2)) := {
      form := ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate.symplecticFormAt
        (g.val chordStart)).transport
        (tangentSpaceCastModel (sphereProductModel (Dart E)) (g.val chordStart)).toLinearEquiv
      complexStructure := mixedStageStationaryStructure G g
      lowerPlane := Q₀
      upperPlane := Q₁
      compatible := hJ
      lowerLagrangian := hL₀
      upperLagrangian := hL₁
      transverse := hcomp.disjoint }
    obtain ⟨η, hη, hInv⟩ :=
      exists_mixedStageChart_smallWeight_principal_isInvertible G φ hnd g ψ hx hFrame hQ₀ hQ₁
    exact ⟨η, hη, ψ, c, hx, hzero, hQ₀, hQ₁,
      mixedStage_normalizedChart_structure_zero G g ψ hx hzero hFrame, hInv⟩
  choose η hη ψ c hmem hzero hl hu hJ hInv using hModels
  let : Finite Chords := finite_baseStageReferenceChords G φ hε hπ
  let : Fintype Chords := Fintype.ofFinite Chords
  obtain ⟨cap, hcap, hcapη⟩ : ∃ cap > (0 : ℝ), ∀ g : Chords, cap ≤ η g := by
    by_cases h : (Finset.univ : Finset Chords).Nonempty
    · exact ⟨Finset.univ.inf' h η, (Finset.lt_inf'_iff h).2 fun g _ ↦ hη g,
        fun g ↦ Finset.inf'_le η (Finset.mem_univ g)⟩
    · exact ⟨1, by norm_num, fun g ↦ (h ⟨g, Finset.mem_univ g⟩).elim⟩
  refine ⟨cap, hcap, ?_⟩
  intro F aL axes P g
  have hH : (P.data ∅).hamiltonian = A.hamiltonian := by
    rw [P.base]
    exact baseStage_selected_hamiltonian_eq G φ F aL
  let g₀ : Chords := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1,
    fun t ht ↦ by rw [← hH]; exact g.property.2.2.2 t ht⟩
  have hFlow : chordFlow (P.data ∅) = chordFlow A := by
    funext r t x
    unfold chordFlow chordVectorField
    rw [hH]
  let N : NeckChart P ∅ g := {
    chart := ψ g₀
    model := c g₀
    center_mem := hmem g₀
    center_zero := hzero g₀
    lower_image := hl g₀
    upper_image := by rw [hFlow]; exact hu g₀
    principal_eq := hJ g₀ }
  exact ⟨N, fun δ hδ ↦ hInv g₀ δ (hδ.trans_le (hcapη g₀))⟩

/-- The very same selected base weight admits a full smooth-transition
neck inverse.  No inverse or alternate neck model is an input. -/
theorem exists_baseNeck_rightInverse {ε cap δ : ℝ}
    (hc : BaseModelWeightCap G φ ε cap) (hδ : 0 < δ) (hd : δ < cap)
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (axes : Dart E → Vec3) (P : OrdinaryStageFamily G φ axes F aL)
    (g : mixedStageChord G (P.data ∅) ∅) :
    ∃ N : NeckChart P ∅ g,
      ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
          StripW1p 0 N.model.planes 4,
        (stripJetOperator 0 N.model.planes 4 (N.symbol δ)).comp I =
          ContinuousLinearMap.id ℝ _ := by
  obtain ⟨N, hInv⟩ := hc.2 F aL axes P g
  obtain ⟨e, he⟩ := stationary_smoothWeightSplice_isInvertible
    (fun side ↦ if side = true then N.model.upperPlane else N.model.lowerPlane) 4
    (N.model.principal 0) δ (hInv δ (by rwa [abs_of_pos hδ]))
  refine ⟨N, e.symm.toContinuousLinearMap, ContinuousLinearMap.ext fun y ↦ ?_⟩
  have h := congrArg (fun f ↦ f (e.symm y)) he
  exact h.symm.trans (e.apply_symm_apply y)

end JainFirst.Pairwise.NativeBaseStageRetained
