module

public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
public import JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
public import JainFirst.NativeInterface.V2.Ends
public import JainFirst.StripEndscDarboux
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Ends
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The moved Lagrangian boundary and its transverse chord corners

The time-one preimage of the upper support is realized by the actual reverse
time map composed with its given embedding. The two embedded Lagrangians are
transverse at each chord's initial point and admit a simultaneous Darboux chart.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsSymplectic)

include hform

omit [FiniteDimensional ℝ F₁] [IsManifold I₁ ∞ N₁] in
/-- The reverse time maps carry Lagrangian embeddings to Lagrangian embeddings. -/
theorem chordFlowReverse_lagrangianEmbedding {i₁ : N₁ → M}
    (h₁ : hform.isNondegenerate.IsLagrangianEmbedding I₁ i₁) (t : ℝ) :
    hform.isNondegenerate.IsLagrangianEmbedding I₁ (chordFlow P t 0 ∘ i₁) := by
  let ψ : M ≃ₘ⟮I, I⟯ M := timeDependentFlowDiffeomorph
    (chordVectorField_complete P hform.isNondegenerate) (by simp)
    (chordVectorField_smooth P hform.isNondegenerate) t 0
  have hψ : SmoothForm.mpullback ψ ψ.contMDiff form = form := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    exact chordFlow_mpullback P hform t 0
  exact (ψ.isLagrangianEmbedding_diffeomorph_comp_iff (J := I₁) (f := i₁)
    (hσ := hform.isNondegenerate) (hσ₂ := hform.isNondegenerate) hψ).2 h₁

omit [I.Boundaryless] [TopologicalSpace N₁] in
/-- The range of the moved upper embedding is the time-one preimage in the
straightened strip's actual boundary condition. -/
theorem chordFlowReverse_range (i₁ : N₁ → M) :
    range (chordFlow P 1 0 ∘ i₁) = chordFlow P 0 1 ⁻¹' range i₁ := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change chordFlow P 0 1 (chordFlow P 1 0 (i₁ a)) ∈ range i₁
    rw [chordFlow_trans P hform.isNondegenerate, chordFlow_self]
    exact mem_range_self a
  · rintro ⟨a, ha⟩
    change i₁ a = chordFlow P 0 1 x at ha
    refine ⟨a, ?_⟩
    change chordFlow P 1 0 (i₁ a) = x
    rw [ha, chordFlow_trans P hform.isNondegenerate, chordFlow_self]

omit [I.Boundaryless] [FiniteDimensional ℝ F₀] [IsManifold I₀ ∞ N₀]
  [FiniteDimensional ℝ F₁] [IsManifold I₁ ∞ N₁] in
/-- The two untwisted Lagrangian tangent images are complementary at the actual
initial point of a chord, by the native pair nondegeneracy and reverse differential. -/
theorem chordFlowReverse_tangent_isCompl {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform.isNondegenerate i₀ i₁ (chordFlow P 0))
    (a : N₀) (b : N₁) (hab : chordFlow P 0 1 (i₀ a) = i₁ b) :
    IsCompl (LinearMap.range (mfderiv I₀ I i₀ a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I (chordFlow P 1 0 ∘ i₁) b).toLinearMap) := by
  let e : E ≃L[ℝ] E := chordFlowTangentTransport P hform.isNondegenerate (i₀ a) 1
  let T₀ : Submodule ℝ E := (mfderiv I₀ I i₀ a).range
  let T₁ : Submodule ℝ E := (mfderiv I₁ I i₁ b).range
  have hc := hnd.2.2.2 a b hab
  change IsCompl (T₀.map (mfderiv I I (chordFlow P 0 1) (i₀ a)).toLinearMap)
    (T₁.map (LinearMap.id : E →ₗ[ℝ] E)) at hc
  have hE : (mfderiv I I (chordFlow P 0 1) (i₀ a)).toLinearMap = e.toLinearMap := by
    ext v
    exact (chordFlowTangentTransport_apply P hform.isNondegenerate (i₀ a) 1 v).symm
  rw [hE, Submodule.map_id] at hc
  have ht := Submodule.isCompl_map e.symm.toLinearEquiv hc
  have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ e.symm_apply_apply v
  rw [← Submodule.map_comp, he, Submodule.map_id] at ht
  have hrev : (mfderiv I I (chordFlow P 1 0) (i₁ b)).toLinearMap = e.symm.toLinearMap := by
    ext v
    exact (congrArg (fun x ↦ (mfderiv I I (chordFlow P 1 0) x v : E)) hab.symm).trans
      ((chordFlowTangentTransport_symm_apply P hform.isNondegenerate (i₀ a) 1 v).symm)
  have hs : ContMDiff I I ∞ (chordFlow P 1 0) :=
    (chordFlow_contMDiff P hform.isNondegenerate).comp
      ((contMDiff_const (c := (1, 0))).prodMk contMDiff_id)
  have hd := mfderiv_comp b ((hs (i₁ b)).mdifferentiableAt (by simp))
    ((hnd.2.1.isImmersion.contMDiff b).mdifferentiableAt (by simp))
  change IsCompl T₀ (LinearMap.range (mfderiv I₁ I (chordFlow P 1 0 ∘ i₁) b).toLinearMap)
  rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hrev]
  exact ht

variable [I₀.Boundaryless] [I₁.Boundaryless]

/-- Every actual chord of a native nondegenerate pair has a simultaneous
centered Darboux chart for the lower support and the moved upper support. -/
theorem exists_chordFlow_endDarbouxChart {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform.isNondegenerate i₀ i₁ (chordFlow P 0))
    (g : HamiltonianChord P (range i₀) (range i₁)) :
    let n := Module.finrank ℝ F₀
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (Q : Submodule ℝ (BoundaryCoordinates n)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧ Disjoint (boundaryPlane n) Q ∧
      (stripEndSymplecticForm n).IsIsotropic (boundaryPlane n) ∧
      (stripEndSymplecticForm n).IsIsotropic Q ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' range i₁) Q ∧
      ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
        form.eval₂ y v w = stripEndSymplecticForm n (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
          (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w) := by
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := g.property.2.1
  have hab : chordFlow P 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow P hform.isNondegenerate g chordFinish
  have hz : i₀ a = (chordFlow P 1 0 ∘ i₁) b := by
    change i₀ a = chordFlow P 1 0 (i₁ b)
    rw [← hab, chordFlow_trans P hform.isNondegenerate, chordFlow_self]
  let J := P.complexStructure.freezeSmooth 0
  have hJapply (x : M) (v : TangentSpace I x) :
      J.toEndomorphism x v = P.complexStructure.tangentEndomorphism (0, x) v := by
    change (P.complexStructure.freezeSmooth 0).toEndomorphism x v = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact P.complexStructure.freeze_apply 0 x v
  have hJ : form.Compatible J := by
    refine ⟨?_, ?_⟩
    · unfold SmoothTwoForm.Invariant
      intro x v w
      simpa only [hJapply] using P.invariant 0 x v w
    · unfold SmoothTwoForm.Tames
      intro x v hv
      simpa only [hJapply] using P.tame 0 x v hv
  obtain ⟨ψ, Q, hx, hzero, hdisj, hI₀, hI₁, hL₀, hL₁, hform_eq, _⟩ :=
    exists_stripEndDarbouxChart hform hJ hnd.1
      (chordFlowReverse_lagrangianEmbedding P hform hnd.2.1 1) hz
      (chordFlowReverse_tangent_isCompl P hform hnd a b hab)
  rw [chordFlowReverse_range P hform] at hL₁
  exact ⟨ψ, Q, ha ▸ hx, ha ▸ hzero, hdisj, hI₀, hI₁, hL₀, hL₁, hform_eq⟩

end JainFirst.Floer.V4

namespace JainFirst.Floer.V4

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private theorem decorated_nativeNondegenerate_iff
    (P : StripData (sphereProductForm (Dart D))) (A B : V2.Label) :
    NativeInterface.V2.NondegeneratePair
      (I₀ := (NativeInterface.V2.graphBranes G φ A).model)
      (I₁ := (NativeInterface.V2.graphBranes G φ B).model)
      P (sphereProductForm_isSymplectic (Dart D)).isNondegenerate
      (NativeInterface.V2.graphBranes G φ A).embedding
      (NativeInterface.V2.graphBranes G φ B).embedding (chordFlow P 0) ↔
    NativeInterface.V2.NondegeneratePair
      (I₀ := V5.braneModel V D A) (I₁ := V5.braneModel V D B)
      P (sphereProductForm_isSymplectic (Dart D)).isNondegenerate
      (decoratedBraneParam G φ A) (decoratedBraneParam G φ B) (chordFlow P 0) := by
  cases A <;> cases B <;> rfl

/-- The actual selected graph chord has a centered two-boundary Darboux chart
in the moving frame on the ambient finite sphere product. -/
theorem exists_roundGraphPairData_endDarbouxChart (X Y : Option V2.Label)
    (g : HamiltonianChord (roundGraphPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :
    let n := Module.finrank ℝ (V5.braneModelSpace V D (V2.decoration X))
    let P := roundGraphPairData G φ X Y
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Dart D)) 𝓘(ℝ, BoundaryCoordinates n)
        (Dart D → UnitSphere) (BoundaryCoordinates n) ∞)
      (Q : Submodule ℝ (BoundaryCoordinates n)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧ Disjoint (boundaryPlane n) Q ∧
      (stripEndSymplecticForm n).IsIsotropic (boundaryPlane n) ∧
      (stripEndSymplecticForm n).IsIsotropic Q ∧
      ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G X) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' V2.decoratedLabels G Y) Q ∧
      ∀ y ∈ ψ.source, ∀ v w : TangentSpace (sphereProductModel (Dart D)) y,
        (sphereProductForm (Dart D)).eval₂ y v w = stripEndSymplecticForm n
          (mfderiv (sphereProductModel (Dart D)) 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
          (mfderiv (sphereProductModel (Dart D)) 𝓘(ℝ, BoundaryCoordinates n) ψ y w) := by
  let P := roundGraphPairData G φ X Y
  let A := V2.decoration X
  let B := V2.decoration Y
  let j₀ := decoratedBraneParam G φ A
  let j₁ := decoratedBraneParam G φ B
  have hnd : NativeInterface.V2.NondegeneratePair (I₀ := V5.braneModel V D A)
      (I₁ := V5.braneModel V D B) P (sphereProductForm_isSymplectic (Dart D)).isNondegenerate
      j₀ j₁ (chordFlow P 0) :=
    (decorated_nativeNondegenerate_iff G φ P A B).1
      (roundGraphPairData_nativeNondegenerate G φ X Y)
  have hr₀ : range j₀ = V2.decoratedLabels G X := range_decoratedBraneParam G φ A
  have hr₁ : range j₁ = V2.decoratedLabels G Y := range_decoratedBraneParam G φ B
  let g' : HamiltonianChord P (range j₀) (range j₁) :=
    ⟨g.val, hr₀.symm ▸ g.property.1, hr₁.symm ▸ g.property.2.1, g.property.2.2⟩
  have h := exists_chordFlow_endDarbouxChart P (sphereProductForm_isSymplectic (Dart D)) hnd g'
  simpa only [g', hr₀, hr₁] using h

end JainFirst.Floer.V4
