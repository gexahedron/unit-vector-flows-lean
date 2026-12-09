module

public import JainFirst.PaperFaithful.Pearl2.DiscJetsInSmoothChart
public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoSourceContacts
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoVariableCompactness
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-! Compactness of the actual first-marked disc with the complementary
contact as its source centre. In this parametrization the limit is the
same axial map used by the normalized weak chart. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

private theorem axial_reparametrize_product (i : Fin 3)
    (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
    (hbase : v.map.val.eval (v.mark 0) = axialBasePoint) :
    ∃ τ : DiscAutomorphism, τ.invFun (v.mark 0) = 1 ∧
      EqOn (v.map.val ∘ τ.toFun) (axialDisc i).map.val closedDisc := by
  obtain ⟨a, ha, haq⟩ := exists_normalized_triangleMarkedDisc i v
  obtain ⟨ρ, hrmap, hrmark⟩ := haq
  have h₁ : ρ.toFun (v.mark 0) = 1 := (hrmark 0).trans ha.1
  have hev : a.map.val.eval (a.mark 0) = axialBasePoint := by
    change DiscModuli.eval 0 (Quotient.mk _ a) = _
    rw [← Quotient.sound (show v.Reparametrized a from ⟨ρ, hrmap, hrmark⟩)]
    exact hbase
  have hax : (axialDisc i).map.val.eval ((axialDisc i).mark 0) = axialBasePoint := by
    have hm : (axialDisc i).mark 0 = (⟨1, by simp⟩ : discBoundary) :=
      Subtype.ext (axialDisc_normalized i).1
    rw [hm]
    exact (axialBoundary_eval i 1).symm.trans (axialBoundary_one i)
  have hEq := triangleNormalized_eqOn_of_evaluation_eq i a (axialDisc i) ha
    (axialDisc_normalized i) (hev.trans hax.symm)
  refine ⟨ρ.symm, h₁, ?_⟩
  intro z hz
  have h := hrmap (ρ.mapsTo_closed_inv hz)
  change v.map.val (ρ.invFun z) = a.map.val (ρ.toFun (ρ.invFun z)) at h
  rw [ρ.inverse.2 hz] at h
  exact h.trans (hEq hz)

private theorem precomposition_static_jets (τ : DiscAutomorphism) (k : ℕ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ iteratedFDerivWithin ℝ k τ.toFun closedDisc)
      (iteratedFDerivWithin ℝ k τ.toFun closedDisc) atTop closedDisc := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

/-- Any sequence of genuine based Maslov-two discs through first
evaluations approaching the axial base has a normalized subsequence
converging in all affine closed-source jets. The same reparametrization
sets the marked source point to one and the unique contact to zero. -/
theorem triangle_maslovTwo_normalized_limit (i : Fin 3)
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hu : ∀ n, (u n).val.relClass = trineDiagonalBasis i) (w : ℕ → discBoundary)
    (hbase : Tendsto (fun n ↦ (u n).val.eval (w n)) atTop (𝓝 axialBasePoint)) :
    ∃ (σ : ℕ → ℕ) (ρ : ℕ → DiscAutomorphism), StrictMono σ ∧
      (∀ n, (ρ n).invFun (w (σ n)) = 1) ∧
      (∀ᶠ n in atTop, MapsTo ((u (σ n)).val ∘ (ρ n).toFun) closedDisc (axialAffineChart i).source ∧
        ∀ z ∈ closedDisc,
          markedCentreContact i (axialAffineChart i ((u (σ n)).val ((ρ n).toFun z))) = 0 ↔ z = 0) ∧
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (axialAffineChart i ∘ (u (σ n)).val ∘ (ρ n).toFun) closedDisc)
        (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc := by
  have hμ (n : ℕ) : trineRelativeMaslov (u n).val.relClass = 2 := by
    rw [hu n, trineRelativeMaslov_diagonalBasis]
  obtain ⟨σ₀, v, hσ₀, -, ⟨ρ₀, hval₀, hjet₀⟩, hclass⟩ :=
    triangle_maslovTwo_limit_of_tame J hJ hconv u hμ
  obtain ⟨n, hn⟩ := hclass.exists
  have hB : v.val.relClass = trineDiagonalBasis i := hn.symm.trans (hu (σ₀ n))
  let a (n : ℕ) := (ρ₀ n).invFun (w (σ₀ n))
  have ha (n : ℕ) : a n ∈ discBoundary := (ρ₀ n).boundary_inv (w (σ₀ n)).property
  obtain ⟨q, hq, κ, hκ, ht⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq ha
  let q' : discBoundary := ⟨q, hq⟩
  let σ := σ₀ ∘ κ
  let ρ (n : ℕ) := ρ₀ (κ n)
  let f (n : ℕ) := (u (σ n)).val ∘ (ρ n).toFun
  have hσ : StrictMono σ := hσ₀.comp hκ
  have hval : TendstoUniformlyOn f v.val atTop closedDisc :=
    hval₀.seq_tendstoUniformlyOn κ hκ.tendsto_atTop
  have hqD : q ∈ closedDisc := sphere_subset_closedBall hq
  have htD : Tendsto (a ∘ κ) atTop (𝓝[closedDisc] q) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall fun n ↦ sphere_subset_closedBall (ha (κ n))⟩
  have hEvalRaw := hval.tendsto_comp (v.val.smooth.continuousOn q hqD) htD
  have hEval : Tendsto (fun n ↦ (u (σ n)).val.eval (w (σ n))) atTop (𝓝 (v.val.eval q')) := by
    rw [tendsto_subtype_rng]
    refine hEvalRaw.congr' (Eventually.of_forall fun n ↦ ?_)
    exact congrArg (u (σ n)).val ((ρ n).inverse.2 (sphere_subset_closedBall (w (σ n)).property))
  let v' : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
    ⟨v, hB, ⟨fun _ ↦ q', fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  obtain ⟨τ, hτMark, hτEq⟩ := axial_reparametrize_product i v'
    (tendsto_nhds_unique hEval (hbase.comp hσ.tendsto_atTop))
  let ψ := axialAffineChart i
  have hvψ : MapsTo v.val closedDisc ψ.source := by
    intro z hz
    have h := hτEq (τ.mapsTo_closed_inv hz)
    change v.val (τ.toFun (τ.invFun z)) = (axialDisc i).map.val (τ.invFun z) at h
    rw [τ.inverse.2 hz] at h
    rw [h]
    exact axialDisc_mem_axialAffineChart i _
  have hS : IsCompact closedDisc := isCompact_closedBall _ _
  have hD : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos
  have hf (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (f n) closedDisc :=
    ((u (σ n)).val.reparametrize (ρ n)).smooth
  obtain ⟨hfψ, hjets⟩ := discJets_tendstoUniformlyOn_inSmoothChart ψ hS hD hf v.val.smooth hvψ hval
    (fun x K hK hKS k ↦ (hjet₀ x K hK hKS k).seq_tendstoUniformlyOn κ hκ.tendsto_atTop)
  let g := ψ ∘ v.val
  let F (n : ℕ) := ψ ∘ f n ∘ τ.toFun
  have hg : ContDiffOn ℝ ∞ g closedDisc :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp v.val.smooth hvψ)
  have hfC : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (ψ ∘ f n) closedDisc :=
    hfψ.mono fun n hn ↦ contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hf n) hn)
  have hFC : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) closedDisc := hfC.mono fun n hn ↦
    hn.comp τ.contDiffOn_closedDisc τ.mapsTo_closed
  have hGEq : EqOn (g ∘ τ.toFun) (triangleDiscCoordinates i) closedDisc := by
    intro z hz
    change ψ (v.val (τ.toFun z)) = _
    exact (congrArg ψ (hτEq hz)).trans (axialAffineChart_axialDisc i z)
  have hFJet (k : ℕ) : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (F n) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc := by
    have hc := tendstoUniformlyOn_iteratedFDerivWithin_comp (T := closedDisc) (L := closedDisc)
      hD hD hS Subset.rfl Subset.rfl τ.contDiffOn_closedDisc hg τ.mapsTo_closed
      (fun z _ ↦ (show ∀ᶠ y in 𝓝[closedDisc] z, y ∈ closedDisc from self_mem_nhdsWithin).mono
        fun _ hz ↦ τ.mapsTo_closed hz)
      (.of_forall fun _ ↦ τ.mapsTo_closed)
      (.of_forall fun _ z _ ↦
        (show ∀ᶠ y in 𝓝[closedDisc] z, y ∈ closedDisc from self_mem_nhdsWithin).mono
          fun _ hz ↦ τ.mapsTo_closed hz)
      (.of_forall fun _ z hz ↦ τ.contDiffOn_closedDisc z hz)
      (hfC.mono fun _ h z hz ↦ h z hz) (precomposition_static_jets τ) hjets k
    exact hc.congr_right (fun _ hz ↦ iteratedFDerivWithin_congr hGEq hz k)
  let Mark (n : ℕ) : discBoundary := ⟨τ.invFun (a (κ n)), τ.boundary_inv (ha (κ n))⟩
  have hMark : Tendsto (fun n ↦ (Mark n : ℂ)) atTop (𝓝 1) := by
    have hq' : τ.invFun q = 1 := hτMark
    have h := (τ.continuous_inv q hqD).tendsto.comp htD
    rwa [hq'] at h
  obtain ⟨η, hηMark, hηcontact, hηJet⟩ := exists_marked_normalized_affineJets i F hFC hFJet Mark hMark
  let R (n : ℕ) := (η n).symm.trans (τ.trans (ρ n))
  refine ⟨σ, R, hσ, ?_, ?_, hηJet⟩
  · intro n
    change (η n).toFun ((Mark n : discBoundary) : ℂ) = 1
    rw [← hηMark n]
    exact (η n).inverse.2 (by simp)
  · filter_upwards [hfψ, hηcontact] with n hn hc
    exact ⟨fun z hz ↦ hn (τ.mapsTo_closed ((η n).mapsTo_closed_inv hz)), hc⟩

end JainFirst.PaperFaithful.Pearl2.Incidence
