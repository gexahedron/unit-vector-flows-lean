module

public import JainFirst.NativeInterface.V2.DiscEndpoints
public import JainFirst.Native.GluingNodalMatching
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Inverting the equation and the one actual disc evaluation

Endpoint acceptance supplies the derivative of the native marked-disc equation
after its two actual automorphisms have been sliced, together with the derivative
of the actual boundary evaluation in brane coordinates. Surjectivity on the
equation kernel and the accepted index imply that equation and evaluation have
a bounded two-sided inverse. In particular, setting the evaluation variation to
zero gives the inverse needed at a stationary-strip/disc node.

The native theorem below has exactly `DiscEndpointAcceptance` as its analytic
premise. It retains the geometric smooth-core equation and the actual evaluation
map. It does not assert a uniform inverse for the plumbed boundary-node operator.
-/

@[expose] public noncomputable section

open Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Linear

variable {B F P : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A regular equation with one kernel-surjective evaluation and the matching
index has a bounded two-sided equation/evaluation inverse. -/
theorem equationEvaluation_inverse (D : B →L[ℝ] F) (ev : B →L[ℝ] P)
    (hD : D.IsFredholm) (hs : Surjective D)
    (hev : ∀ z, ∃ x, D x = 0 ∧ ev x = z) (hi : D.index = finrank ℝ P) :
    ∃ Q : (F × P) →L[ℝ] B,
      (D.prod ev).comp Q = ContinuousLinearMap.id ℝ _ ∧
      Q.comp (D.prod ev) = ContinuousLinearMap.id ℝ _ := by
  have hsurj : Surjective (ev.domRestrict D.ker) := by
    intro z
    obtain ⟨x, hx, he⟩ := hev z
    exact ⟨⟨x, hx⟩, he⟩
  have hfixed := Gluing.fixedEvaluation_bijective D ev hD hs hsurj hi
  have hinj : Injective (D.prod ev) := by
    intro x y hxy
    have h₁ : D x = D y := congrArg Prod.fst hxy
    have h₂ : ev x = ev y := congrArg Prod.snd hxy
    have he : ev (x - y) = 0 := by rw [map_sub, h₂, sub_self]
    have hz : (D.domRestrict ev.ker) ⟨x - y, he⟩ = 0 := by
      change D (x - y) = 0
      rw [map_sub, h₁, sub_self]
    have hx0 : (⟨x - y, he⟩ : ev.ker) = 0 :=
      hfixed.injective (hz.trans (map_zero _).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hx0)
  obtain ⟨Q₀, hQ₀⟩ := StripGluing.exists_rightInverse_of_surjective_fredholm D hD hs
  have := hD.finite_ker
  obtain ⟨S, hS⟩ := StripGluing.exists_rightInverse_of_surjective_fredholm
    (ev.domRestrict D.ker) (ContinuousLinearMap.isFredholm_of_finiteDimensional _) hsurj
  let V := D.ker.subtypeL.comp S
  have hDV (z : P) : D (V z) = 0 := (S z).property
  have hevV (z : P) : ev (V z) = z := DFunLike.congr_fun hS z
  let Q : (F × P) →L[ℝ] B :=
    Q₀.comp (ContinuousLinearMap.fst ℝ F P) + V.comp
      (ContinuousLinearMap.snd ℝ F P - ev.comp (Q₀.comp (ContinuousLinearMap.fst ℝ F P)))
  have hright : (D.prod ev).comp Q = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    rintro ⟨f, z⟩
    have hQf : D (Q₀ f) = f := DFunLike.congr_fun hQ₀ f
    apply Prod.ext
    · change D (Q₀ f + V (z - ev (Q₀ f))) = f
      rw [map_add, hQf, hDV, add_zero]
    · change ev (Q₀ f + V (z - ev (Q₀ f))) = z
      rw [map_add, hevV, add_sub_cancel]
  refine ⟨Q, hright, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply hinj
  exact DFunLike.congr_fun hright (D.prod ev x)

end Linear

open NativeInterface NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The literal raw first-jet completion of the actual compact disc. -/
abbrev discModel (planes : ℂ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
    (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ planes) p

/-- The literal target of the native compact-disc equation. -/
abbrev discTarget (p : ℝ≥0∞) :=
  Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc)

/-- The inherited marked-disc slice norm with the literal subtype topology. -/
@[instance_reducible] def discSliceNormedAddCommGroup (planes : ℂ → Submodule ℝ E)
    (slice : discModel planes p →L[ℝ] ℝ × ℝ) : NormedAddCommGroup slice.ker := by
  let N := slice.ker.normedAddCommGroup
  have htop : (inferInstance : TopologicalSpace slice.ker) =
      N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
  exact
    { toNorm := N.toNorm
      toAddCommGroup := slice.ker.addCommGroup
      toMetricSpace := N.toMetricSpace.replaceTopology htop
      dist_eq := N.dist_eq }

attribute [local instance] discSliceNormedAddCommGroup

/-- The actual real scalar action in that inherited disc-slice norm. -/
@[instance_reducible] def discSliceNormedSpace (planes : ℂ → Submodule ℝ E)
    (slice : discModel planes p →L[ℝ] ℝ × ℝ) : NormedSpace ℝ slice.ker := by
  exact
    { __ := slice.ker.module
      norm_smul_le a x := norm_smul_le a (x.val : discModel planes p) }

attribute [local instance] discSliceNormedSpace

/-- Every actual endpoint fibre point has a native equation/evaluation derivative
with a bounded two-sided inverse. All maps in the conclusion are tied to its
actual representative, CR residual and single boundary evaluation. -/
theorem discEndpoint_equationEvaluation_inverse
    (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
    (μ : Floer.DiscClass L → ℤ) (point : L)
    (hreg : DiscEndpointAcceptance brane J μ point p)
    (v : Floer.MaslovTwoEvaluationFiber J μ point) :
    ∃ (u : Floer.MarkedDisc J 1 v.1.val) (planes : ℂ → Submodule ℝ E)
      (U core : Set (discModel planes p)) (map : discModel planes p → ℂ → M)
      (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
      (f : discModel planes p → discTarget (E := E) p)
      (slice : discModel planes p →L[ℝ] ℝ × ℝ)
      (y : brane.carrier) (eval : slice.ker → brane.modelSpace),
      (Quotient.mk _ u : Floer.DiscModuli J 1 v.1.val) = v.2.val ∧
      u.mark 0 = ⟨1, by simp [Floer.discBoundary]⟩ ∧
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      map 0 = u.map.val.toFun ∧ ContDiffOn ℝ ∞ f U ∧ f 0 = 0 ∧
      (∀ q ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map q) Floer.closedDisc ∧
        (f q : ℂ → E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
          (fun w ↦ frame q w (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
            ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm Complex.I) -
            J (map q w) (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm 1))))) ∧
      (∀ q ∈ core, ∀ w ∈ Floer.discBoundary, ∀ z,
        frame q w z ∈ planes w ↔ brane.TangentAt (map q w) z) ∧
      brane.embedding y = point.val ∧
      (∀ q : slice.ker, q.val ∈ U → ∃ z : brane.carrier,
        brane.embedding z = map q.val 1 ∧ z ∈ (extChartAt brane.model y).source ∧
          eval q = extChartAt brane.model y z - extChartAt brane.model y y) ∧
      let D := (fderiv ℝ f 0).comp slice.ker.subtypeL
      let evaluation := fderiv ℝ eval 0
      HasFDerivAt f (fderiv ℝ f 0) 0 ∧ HasFDerivAt eval evaluation 0 ∧
        ∃ Q : (discTarget (E := E) p × brane.modelSpace) →L[ℝ] slice.ker,
          (D.prod evaluation).comp Q = ContinuousLinearMap.id ℝ _ ∧
          Q.comp (D.prod evaluation) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨u, hquot, hmark, planes, U, core, map, frame, f, slice, orbit₀, orbit₁,
    hU, hcore, hsub, hdense, hmap, hf, hf₀, htube, hcr, hplanes, hvariation,
    hbound, horbit₀, horbit₁, hslice₀, hslice₁, hquotient, y, eval, hy, heval,
    hfd, hed, hker₀, hker₁, hFred, hindex, hFredSlice, hindexSlice, honto, hev⟩ := hreg.2.2 v
  refine ⟨u, planes, U, core, map, frame, f, slice, y, eval, hquot, hmark,
    hU, hcore, hsub, hdense, hmap, hf, hf₀, hcr, hplanes, hy, heval, hfd, hed, ?_⟩
  exact equationEvaluation_inverse ((fderiv ℝ f 0).comp slice.ker.subtypeL)
    (fderiv ℝ eval 0) hFredSlice honto hev hindexSlice

end JainFirst.Native.BlockG3
