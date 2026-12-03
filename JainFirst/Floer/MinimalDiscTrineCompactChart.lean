module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoVariableCompactness
import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import JainFirst.PaperFaithful.Pearl2.DiscJetsInSmoothChart
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.Floer.DiscPotential
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Every nearby minimal trine sequence reaches a genuine model chart

The unbubbled compactness theorem, followed by the actual J₀ marked-orbit
classification, chooses one physical target rotation and fixes one further
source automorphism. The extracted maps land in the same genuine affine
chart and converge there in all closed-source jets to the literal cyclic
model, with their full integral class eventually fixed. No marked evaluation,
preselected model, or coordinate convergence is supplied as a hypothesis.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

private def firstMark : discBoundary := ⟨1, by simp⟩

/-- Actual source and physical target changes identify every minimal product
trine disc with a literal cyclic model on the whole closed source. -/
theorem exists_trineRotatedModel_reparametrize
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hu : trineRelativeMaslov u.val.relClass = 2) :
    ∃ (i : Fin 3) (g : TriangleRotationGroup) (τ : DiscAutomorphism),
      u.val.relClass = trineDiagonalBasis i ∧
      EqOn (u.val ∘ τ.toFun)
        (fun z ↦ triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)))
        closedDisc := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support u hu
  let w : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
    ⟨u, hi, ⟨fun _ ↦ firstMark, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  let p := w.map.val.eval (w.mark 0)
  let q : DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p :=
    ⟨Quotient.mk _ w, rfl⟩
  obtain ⟨g, hg, _⟩ := exists_triangleRotatedReference i p q
  have hw : (triangleRotatedReference i g).Reparametrized w := Quotient.exact hg
  obtain ⟨τ, hτ, _⟩ := hw
  refine ⟨i, g, τ, hi, fun z hz ↦ ?_⟩
  exact (hτ hz).symm.trans (triangleRotatedReference_apply i g z)

private theorem uniqueDiff_closedDisc : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

private theorem precomposition_static_jets (τ : DiscAutomorphism) (k : ℕ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ iteratedFDerivWithin ℝ k τ.toFun closedDisc)
      (iteratedFDerivWithin ℝ k τ.toFun closedDisc) atTop closedDisc := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

/-- Every sequence of actual tame Maslov-two trine discs through structures
converging to the product structure has a single source-and-target normalized
subsequence in the literal nonlinear Sobolev model's affine coordinates.
The full relative class and every closed-source jet are retained. -/
theorem trine_maslovTwo_rotatedAffine_limit
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hu : ∀ n, trineRelativeMaslov (u n).val.relClass = 2) :
    ∃ (σ : ℕ → ℕ) (i : Fin 3) (g : TriangleRotationGroup) (ρ : ℕ → DiscAutomorphism),
      StrictMono σ ∧
      (∀ᶠ n in atTop,
        MapsTo ((u (σ n)).val ∘ (ρ n).toFun) closedDisc (trineRotatedAffineChart i g).source ∧
        (u (σ n)).val.relClass = trineDiagonalBasis i) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (trineRotatedAffineChart i g ∘ (u (σ n)).val ∘ (ρ n).toFun) closedDisc)
        (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc := by
  obtain ⟨σ, v, hσ, hv, ⟨f, hval, hjet⟩, hclass⟩ :=
    triangle_maslovTwo_limit_of_tame J hJ hconv u hu
  obtain ⟨i, g, τ, hB, hτ⟩ := exists_trineRotatedModel_reparametrize v hv
  let ψ := trineRotatedAffineChart i g
  let F (n : ℕ) := (u (σ n)).val ∘ (f n).toFun
  have hvψ : MapsTo v.val closedDisc ψ.source := by
    intro z hz
    have he := hτ (τ.mapsTo_closed_inv hz)
    change v.val (τ.toFun (τ.invFun z)) = _ at he
    rw [τ.inverse.2 hz] at he
    rw [he]
    exact rotatedModel_mem_trineRotatedAffineChart i g _
  have hf (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (F n) closedDisc :=
    ((u (σ n)).val.reparametrize (f n)).smooth
  obtain ⟨hfψ, hjets⟩ := discJets_tendstoUniformlyOn_inSmoothChart ψ
    (isCompact_closedBall _ _) uniqueDiff_closedDisc hf v.val.smooth hvψ hval hjet
  let R (n : ℕ) := τ.trans (f n)
  refine ⟨σ, i, g, R, hσ, ?_, ?_⟩
  · filter_upwards [hfψ, hclass] with n hn hc
    exact ⟨hn.comp τ.mapsTo_closed, hc.trans hB⟩
  · intro k
    let G := ψ ∘ v.val
    have hg : ContDiffOn ℝ ∞ G closedDisc :=
      contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp v.val.smooth hvψ)
    have hfC : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (ψ ∘ F n) closedDisc := hfψ.mono fun n hn ↦
      contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hf n) hn)
    have hGEq : EqOn (G ∘ τ.toFun) (triangleDiscCoordinates i) closedDisc := by
      intro z hz
      exact (congrArg ψ (hτ hz)).trans (trineRotatedAffineChart_rotatedModel i g z)
    have hc := tendstoUniformlyOn_iteratedFDerivWithin_comp (T := closedDisc) (L := closedDisc)
      uniqueDiff_closedDisc uniqueDiff_closedDisc (isCompact_closedBall _ _) Subset.rfl Subset.rfl
      τ.contDiffOn_closedDisc hg τ.mapsTo_closed
      (fun z _ ↦ (show ∀ᶠ y in 𝓝[closedDisc] z, y ∈ closedDisc from self_mem_nhdsWithin).mono
        fun _ hz ↦ τ.mapsTo_closed hz)
      (.of_forall fun _ ↦ τ.mapsTo_closed)
      (.of_forall fun _ z _ ↦
        (show ∀ᶠ y in 𝓝[closedDisc] z, y ∈ closedDisc from self_mem_nhdsWithin).mono
          fun _ hz ↦ τ.mapsTo_closed hz)
      (.of_forall fun _ z hz ↦ τ.contDiffOn_closedDisc z hz)
      (hfC.mono fun _ h z hz ↦ h z hz) (precomposition_static_jets τ) hjets k
    exact hc.congr_right (fun _ hz ↦ iteratedFDerivWithin_congr hGEq hz k)

end JainFirst.PaperFaithful.Pearl2
