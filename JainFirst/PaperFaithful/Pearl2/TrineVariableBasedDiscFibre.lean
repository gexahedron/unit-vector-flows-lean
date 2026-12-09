module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoNormalizedCompactness
public import JainFirst.PaperFaithful.Pearl2.TrineNormalizedDiscUniqueness
public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineStructures
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Disc
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! Nearby based one-marked physical discs in each minimal integral
class have one conformal orbit. Both actual reparametrizations and the
strong limits used to compare them are kept in the proof. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "V" => TrineComplexCoordinates
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private def reparametrizeAtOne {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    {B : IntegralTrineRelativeSecondHomology} (u : MarkedDisc (L := triangle) J 1 B)
    (f : DiscAutomorphism) : MarkedDisc (L := triangle) J 1 B :=
  ⟨u.map.reparametrize f,
    by
      change (u.map.val.reparametrize f).relClass = B
      rw [Disc.relClass_reparametrize, u.class_eq],
    ⟨fun _ ↦ triangleFirstMark, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

private theorem reparametrizeAtOne_reparametrized
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {B : IntegralTrineRelativeSecondHomology}
    (u : MarkedDisc (L := triangle) J 1 B) (f : DiscAutomorphism)
    (hf : f.invFun (u.mark 0) = 1) : u.Reparametrized (reparametrizeAtOne u f) :=
  ⟨f.symm, fun z hz ↦ congrArg u.map.val (f.inverse.2 hz).symm, fun j ↦ by
    fin_cases j
    exact hf⟩

private theorem reparametrizeAtOne_first
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {B : IntegralTrineRelativeSecondHomology}
    (u : MarkedDisc (L := triangle) J 1 B) (f : DiscAutomorphism)
    (hf : f.invFun (u.mark 0) = 1) :
    (reparametrizeAtOne u f).map.val.eval triangleFirstMark = u.map.val.eval (u.mark 0) := by
  apply Subtype.ext
  change u.map.val (f.toFun 1) = u.map.val (u.mark 0)
  exact congrArg u.map.val (by
    simpa only [hf] using f.inverse.2 (sphere_subset_closedBall (u.mark 0).property))

private theorem affineBaseMark (i : Fin 3) :
    axialAffineChart i axialBasePoint.val = triangleDiscCoordinates i 1 := by
  have he : (axialDisc i).map.val 1 = axialBasePoint.val :=
    congrArg Subtype.val ((axialBoundary_eval i 1).symm.trans (axialBoundary_one i))
  rw [← he, axialAffineChart_axialDisc]

private theorem affineBaseMark_mem (i : Fin 3) : axialBasePoint.val ∈ (axialAffineChart i).source := by
  have he : (axialDisc i).map.val 1 = axialBasePoint.val :=
    congrArg Subtype.val ((axialBoundary_eval i 1).symm.trans (axialBoundary_one i))
  rw [← he]
  exact axialDisc_mem_axialAffineChart i 1

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

include hq in
/-- For a smoothly varying tame target structure through the product
structure, every actual one-marked fibre in the specified minimal
class through the moving base point is locally subsingleton. -/
theorem eventually_subsingleton_variableBasedDiscFibre [CompleteSpace T] (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ t : ℕ → T, Tendsto t atTop (𝓝 0) → StructuresConverge (J ∘ t) triangleProductStructure)
    (hCJ : ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (p : T → TrineLevel) (hp₀ : p 0 = axialBasePoint) (hp : ContMDiffAt 𝓘(ℝ, T) Iₜ 1 p 0) :
    ∀ᶠ t in 𝓝 (0 : T), Subsingleton (DiscEvaluationFiber (L := triangle) (J t) (trineDiagonalBasis i) (p t)) := by
  classical
  by_contra H
  have hbad : ∃ᶠ t in 𝓝 (0 : T),
      ∃ a b : DiscEvaluationFiber (L := triangle) (J t) (trineDiagonalBasis i) (p t), a ≠ b := by
    refine (not_eventually.1 H).mono fun t ht ↦ ?_
    by_contra! he
    exact ht ⟨he⟩
  obtain ⟨s, hs, hpair⟩ := exists_seq_forall_of_frequently hbad
  choose a b hab using hpair
  choose u huq using fun n ↦ Quotient.exists_rep (a n).val
  choose v hvq using fun n ↦ Quotient.exists_rep (b n).val
  have hue (n : ℕ) : (u n).map.val.eval ((u n).mark 0) = p (s n) := by
    change DiscModuli.eval 0 (Quotient.mk _ (u n)) = _
    rw [huq]
    exact (a n).property
  have hve (n : ℕ) : (v n).map.val.eval ((v n).mark 0) = p (s n) := by
    change DiscModuli.eval 0 (Quotient.mk _ (v n)) = _
    rw [hvq]
    exact (b n).property
  have hlim : Tendsto (p ∘ s) atTop (𝓝 axialBasePoint) := by
    rw [← hp₀]
    exact hp.continuousAt.tendsto.comp hs
  obtain ⟨σ, R, hσ, hRm, hRU, hRj⟩ := triangle_maslovTwo_normalized_limit i (J ∘ s)
    (fun n ↦ hJ (s n)) (hconv s hs) (fun n ↦ (u n).map) (fun n ↦ (u n).class_eq)
    (fun n ↦ (u n).mark 0) (by simpa only [hue, Function.comp_def] using hlim)
  have hsσ := hs.comp hσ.tendsto_atTop
  obtain ⟨τ, S, hτ, hSm, hSU, hSj⟩ := triangle_maslovTwo_normalized_limit i (J ∘ s ∘ σ)
    (fun n ↦ hJ (s (σ n))) (hconv (s ∘ σ) hsσ) (fun n ↦ (v (σ n)).map)
    (fun n ↦ (v (σ n)).class_eq) (fun n ↦ (v (σ n)).mark 0)
    (by simpa only [Function.comp_def, hve] using hlim.comp hσ.tendsto_atTop)
  let k : ℕ → ℕ := σ ∘ τ
  let r : ℕ → T := s ∘ k
  let U (n : ℕ) := reparametrizeAtOne (u (k n)) (R (τ n))
  let W (n : ℕ) := reparametrizeAtOne (v (k n)) (S n)
  have hru (n : ℕ) : (u (k n)).Reparametrized (U n) :=
    reparametrizeAtOne_reparametrized _ _ (hRm (τ n))
  have hrv (n : ℕ) : (v (k n)).Reparametrized (W n) :=
    reparametrizeAtOne_reparametrized _ _ (hSm n)
  have hUe (n : ℕ) : (U n).map.val 1 = (p (r n)).val := congrArg Subtype.val
    ((reparametrizeAtOne_first (u (k n)) (R (τ n)) (hRm (τ n))).trans (hue (k n)))
  have hWe (n : ℕ) : (W n).map.val 1 = (p (r n)).val := congrArg Subtype.val
    ((reparametrizeAtOne_first (v (k n)) (S n) (hSm n)).trans (hve (k n)))
  let ψ := axialAffineChart i
  let Jc (x : T × V) := (J x.1).chartPushforward ψ.toOpenPartialHomeomorph x.2
  have hJc : ∀ x, Jc (0, x) = standardComplexEndomorphism := by
    intro x
    change (J 0).chartPushforward ψ.toOpenPartialHomeomorph x = _
    rw [hJ₀, axialAffineChart_productCoefficient]
  let A := discStructureCorrection Jc
  have hA := discStructureCorrection_contDiff Jc hCJ
  have ha₀ (x : V) : A (0, x) = 0 := discStructureCorrection_zero Jc hJc x
  let d (t : T) := markedBoundaryReadout i (ψ (p t).val - triangleDiscCoordinates i 1)
  have he₀ : d 0 = 0 := by simp [d, ψ, hp₀, affineBaseMark]
  have hP : (p 0).val ∈ ψ.source := by rw [hp₀]; exact affineBaseMark_mem i
  have hPd : ContDiffAt ℝ 1 (fun t ↦ ψ (p t).val) 0 := by
    have hc := (isLagrangianEmbedding_trineLevel.isImmersion.contMDiff.of_le (by simp :
      (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffAt.comp 0 hp
    have hψ := ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hP)
    exact contMDiffAt_iff_contDiffAt.1 (((hψ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).comp 0 hc)
  have hD : ContDiffAt ℝ 1 d 0 := (markedBoundaryReadout i).contDiff.contDiffAt.comp 0 (hPd.sub contDiffAt_const)
  have hU' := hτ.tendsto_atTop.eventually hRU
  have hjU := fun j ↦ (hRj j).seq_tendstoUniformlyOn τ hτ.tendsto_atTop
  have hEq := normalizedTrineDisc_eqOn_eventually hq i J r (hsσ.comp hτ.tendsto_atTop)
    Jc (fun _ _ ↦ rfl) hA ha₀ d hD he₀ (fun n ↦ (U n).map) (fun n ↦ (W n).map)
    ((hU'.and hSU).mono fun _ hn ↦ ⟨hn.1.1, hn.2.1⟩)
    (hU'.mono fun n hn ↦ ⟨congrArg (fun y ↦ markedBoundaryReadout i (ψ y - triangleDiscCoordinates i 1))
      (hUe n), (hn.2 0 (by simp)).2 rfl⟩)
    (hSU.mono fun n hn ↦ ⟨congrArg (fun y ↦ markedBoundaryReadout i (ψ y - triangleDiscCoordinates i 1))
      (hWe n), (hn.2 0 (by simp)).2 rfl⟩) hjU hSj
  obtain ⟨n, hn⟩ := hEq.exists
  have hUW : (U n).Reparametrized (W n) := ⟨DiscAutomorphism.refl, hn, fun j ↦ by fin_cases j; rfl⟩
  let D := DiscModuli (L := triangle) (J (r n)) 1 (trineDiagonalBasis i)
  have hqU : (Quotient.mk _ (u (k n)) : D) = Quotient.mk _ (U n) := Quotient.sound (hru n)
  have hqW : (Quotient.mk _ (v (k n)) : D) = Quotient.mk _ (W n) := Quotient.sound (hrv n)
  have hqUW : (Quotient.mk _ (U n) : D) = Quotient.mk _ (W n) := Quotient.sound hUW
  have heq := hqU.trans (hqUW.trans hqW.symm)
  exact hab (k n) (Subtype.ext ((huq (k n)).symm.trans (heq.trans (hvq (k n)))))

end JainFirst.PaperFaithful.Pearl2.Incidence
