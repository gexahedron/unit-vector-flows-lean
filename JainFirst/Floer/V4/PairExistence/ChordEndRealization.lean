module

public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import JainFirst.GluingSpliceSpectral
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Spectral realization of actual nondegenerate chord ends

The inverse actual flow differential supplies the frame. It sends the transported
lower plane and the upper plane to complementary subspaces in the initial model.
The positive gap is the native transverse-boundary coercivity inequality.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

open NativeInterface.V2 (BraneData EndSpectralRealization)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsNondegenerate)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] in
private theorem tangentAt_iff_mem_tangent (B : BraneData I M)
    (hB : Injective B.embedding) (b : B.carrier) {x : M} (hb : B.embedding b = x)
    (v : TangentSpace I x) :
    B.TangentAt x v ↔ (show E from v) ∈ (B.tangent b : Submodule ℝ E) := by
  constructor
  · rintro ⟨a, ha, hv⟩
    have he : a = b := hB (ha.trans hb.symm)
    subst a
    change v ∈ (B.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E) at hv
    simpa only [Submodule.map_id] using hv
  · intro hv
    refine ⟨b, hb, ?_⟩
    change v ∈ (B.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E)
    simpa only [Submodule.map_id] using hv

include hform

/-- The actual smooth and transverse native pair supplies the end spectral realization
for every actual chord with the same two supports. -/
theorem exists_endSpectralRealization_chordFlow
    (lower upper : BraneData I M) {L₀ L₁ : Set M}
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hnd : NativeInterface.V2.NondegeneratePair
      (I₀ := lower.model) (I₁ := upper.model) P hform lower.embedding upper.embedding
      (chordFlow P 0))
    (g : HamiltonianChord P L₀ L₁) :
    ∃ gap, EndSpectralRealization P lower upper (chordFlow P 0) g gap := by
  have hchord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.val (chordParameter t) = chordFlow P 0 t (g.val chordStart) := by
    have htime : (chordParameter t).val = t := congrArg Subtype.val
      (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem _ ht)
    rw [← chord_eq_flow P hform g (chordParameter t), htime]
  have hlow : g.val chordStart ∈ lower.support := hL₀.symm ▸ g.property.1
  have hupp : g.val chordFinish ∈ upper.support := hL₁.symm ▸ g.property.2.1
  obtain ⟨a, ha⟩ := hlow
  obtain ⟨b, hb⟩ := hupp
  let x := g.val chordStart
  let e (t : ℝ) : E ≃L[ℝ] E := chordFlowTangentTransport P hform x t
  let J : ℝ → AlmostComplexStructure E := chordFlowPulledStructure P hform x
  let T₀ : Submodule ℝ E := lower.tangent a
  let T₁ : Submodule ℝ E := upper.tangent b
  let F₁ := T₁.map (e 1).symm.toLinearMap
  let frame (t : ℝ) : TangentSpace I (g.val (chordParameter t)) ≃L[ℝ] E := (e t).symm
  have he0 (v : E) : e 0 v = v := by
    change chordFlowTangentTransport P hform x 0 v = v
    rw [chordFlowTangentTransport_apply,
      show chordFlow P 0 0 = id from funext (chordFlow_self P 0), mfderiv_id]
    rfl
  have hsymm0 (v : E) : (e 0).symm v = v :=
    (he0 ((e 0).symm v)).symm.trans ((e 0).apply_symm_apply v)
  have hmatch : chordFlow P 0 1 (lower.embedding a) = upper.embedding b := by
    rw [ha, hb]
    exact chord_eq_flow P hform g chordFinish
  have hcomp := hnd.2.2.2 a b hmatch
  have hder : (mfderiv I I (chordFlow P 0 1) (lower.embedding a)).toLinearMap =
      (e 1).toLinearMap := by
    change (mfderiv I I (chordFlow P 0 1) (lower.embedding a)).toLinearMap =
      (chordFlowTangentTransport P hform x 1).toLinearMap
    apply LinearMap.ext
    intro v
    change mfderiv I I (chordFlow P 0 1) (lower.embedding a) v =
      chordFlowTangentTransport P hform x 1 v
    rw [chordFlowTangentTransport_apply]
    exact congrArg (fun (y : M) ↦ (show E from mfderiv I I (chordFlow P 0 1) y v)) ha
  change IsCompl (T₀.map (mfderiv I I (chordFlow P 0 1)
    (lower.embedding a)).toLinearMap) (T₁.map LinearMap.id) at hcomp
  rw [hder, Submodule.map_id] at hcomp
  have hplanes : IsCompl T₀ F₁ := by
    have hm := Submodule.isCompl_map (e 1).symm.toLinearEquiv hcomp
    have hinv : (e 1).symm.toLinearMap.comp (e 1).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (e 1).symm_apply_apply v
    rwa [← Submodule.map_comp, hinv, Submodule.map_id] at hm
  have hplanes' : StripGluing.TransverseChordPlanes (fun _ ↦ 0) T₀ F₁ := by
    apply (StripGluing.transverseChordPlanes_iff_disjoint_map continuous_const T₀ F₁).2
    simpa [show (1 : Module.End ℝ E) = LinearMap.id from rfl] using hplanes.disjoint
  have hJ : Continuous J := continuous_chordFlowPulledStructure P hform x
  obtain ⟨gap, hgap, hbound⟩ := StripGluing.exists_chord_spectralGap continuous_const hJ hplanes'
  refine ⟨gap, hchord, frame, J, T₀, F₁, ?_, ?_, ?_, ?_, ⟨hgap, hbound⟩⟩
  · intro t _ v
    change (e t).symm (mfderiv I I (chordFlow P 0 t) x v) = (e 0).symm v
    rw [← chordFlowTangentTransport_apply P hform x t v]
    change (e t).symm (e t v) = (e 0).symm v
    rw [(e t).symm_apply_apply, hsymm0]
  · intro t ht v
    change (e t).symm (P.complexStructure.tangentEndomorphism (t, chordFlow P 0 t x)
      (e t ((e t).symm v))) = (e t).symm (P.complexStructure.tangentEndomorphism
        (t, g.val (chordParameter t)) v)
    rw [(e t).apply_symm_apply]
    exact congrArg (fun (y : M) ↦ (e t).symm (P.complexStructure.tangentEndomorphism (t, y) v))
      (hchord t ht).symm
  · intro v
    have h0 : chordParameter 0 = chordStart := by ext; simp [chordParameter, projIcc]
    have ha0 := ha.trans (congrArg g.val h0).symm
    change (e 0).symm v ∈ T₀ ↔ lower.TangentAt (g.val (chordParameter 0)) v
    rw [hsymm0, tangentAt_iff_mem_tangent lower hnd.1.isEmbedding.injective a ha0]
  · intro v
    have h1 : chordParameter 1 = chordFinish := by ext; simp [chordParameter, projIcc]
    have hb1 := hb.trans (congrArg g.val h1).symm
    change (e 1).symm v ∈ F₁ ↔ upper.TangentAt (g.val (chordParameter 1)) v
    rw [tangentAt_iff_mem_tangent upper hnd.2.1.isEmbedding.injective b hb1]
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ (e 1).symm.injective hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

end JainFirst.Floer.V4
