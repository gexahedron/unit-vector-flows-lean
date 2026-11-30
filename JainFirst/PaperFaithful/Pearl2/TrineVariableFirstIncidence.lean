module

public import JainFirst.PaperFaithful.Pearl2.TrineActualStableCut
public import JainFirst.PaperFaithful.Pearl2.TrineVariableBasedDiscFibre
public import JainFirst.PaperFaithful.Pearl2.TrineVariableFirstEvaluation
public import JainFirst.PaperFaithful.Pearl2.TrineVariableSecondMark
import all JainFirst.PaperFaithful.Pearl2.TrineVariableBasedDiscFibre
import all JainFirst.PaperFaithful.Pearl2.TrineActualStableTrace
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! The exhaustive actual two-marked first incidence along a smoothly
varying tame target structure, with both marks and integral class retained. -/

public noncomputable section

open Complex Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff ENNReal LinearAlgebra.Projectivization Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

include hq in
private theorem eventually_nonempty_variableBasedDiscFibre [CompleteSpace T] (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hCJ : ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (p : T → TrineLevel) (hp₀ : p 0 = axialBasePoint) (hp : ContMDiffAt 𝓘(ℝ, T) Iₚ 1 p 0) :
    ∀ᶠ t in 𝓝 (0 : T), Nonempty (DiscEvaluationFiber (L := triangle) (J t) (trineDiagonalBasis i) (p t)) := by
  obtain ⟨_, -, -, h⟩ := exists_variableTrineFirstEvaluation_branch hq i J hJ₀ hJ hCJ p hp₀ hp
  filter_upwards [h] with t ht
  obtain ⟨v, hvB, hvp, -, -⟩ := ht
  let v' : MarkedDisc (L := triangle) (J t) 1 (trineDiagonalBasis i) :=
    ⟨v, hvB, ⟨fun _ ↦ triangleFirstMark, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact ⟨⟨Quotient.mk _ v', hvp⟩⟩

/-- The physical stable-one cut, pulled back under the actual moving
projective model. -/
def movedStableOne (e : T × P → P) (t : T) : Set TrineLevel :=
  {p | ShearStableOne (e (t, projectiveTrineHomeomorph.symm p))}

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
private theorem card_secondBoundaryCut_of_unique_circle
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {B : IntegralTrineRelativeSecondHomology}
    (u : MarkedDisc (L := triangle) J 1 B) (e : T × P → P) (t : T)
    (h : ∃! w : Circle, w ≠ 1 ∧ ShearStableOne (movedDiscBoundary e t u.map.val w)) :
    Nat.card (SecondBoundaryCut u (movedStableOne e t)) = 1 := by
  obtain ⟨w, ⟨hw, hs⟩, huniq⟩ := h
  let m : discBoundary := ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩
  have hm : m ≠ triangleFirstMark := by
    intro he
    apply hw
    apply Circle.ext
    exact congrArg Subtype.val he
  apply Nat.card_eq_one_iff_exists.2
  refine ⟨⟨m, hm, hs⟩, ?_⟩
  intro z
  let c : Circle := ⟨(z.val : ℂ), z.val.property⟩
  have hc : c ≠ 1 := by
    intro he
    apply z.property.1
    apply Subtype.ext
    exact congrArg (fun w : Circle ↦ (w : ℂ)) he
  have hcs : ShearStableOne (movedDiscBoundary e t u.map.val c) := z.property.2
  have he := huniq c ⟨hc, hcs⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : Circle ↦ (w : ℂ)) he

include hq in
/-- Every nearby physical incidence in a diagonal Maslov-two class
has exactly one conformal orbit, through the moving physical first
point and cut by the moving stable-one cell at its second mark. -/
theorem eventually_card_one_variableFirstIncidence [CompleteSpace T] (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ t : ℕ → T, Tendsto t atTop (𝓝 0) → StructuresConverge (J ∘ t) triangleProductStructure)
    (hCJ : ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (p : T → TrineLevel) (hp₀ : p 0 = axialBasePoint) (hp : ContMDiffAt 𝓘(ℝ, T) Iₚ 1 p 0)
    (e : T × P → P) (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ e) (he₀ : ∀ x, e (0, x) = x) :
    ∀ᶠ t in 𝓝 (0 : T),
      Nat.card (BasedSecondIncidence (J t) (trineDiagonalBasis i) (p t) (movedStableOne e t)) = 1 := by
  classical
  let F (t : T) := DiscEvaluationFiber (L := triangle) (J t) (trineDiagonalBasis i) (p t)
  have hn : ∀ᶠ t in 𝓝 (0 : T), Nonempty (F t) :=
    eventually_nonempty_variableBasedDiscFibre hq i J hJ₀ hJ hCJ p hp₀ hp
  have ht : ∀ᶠ t in 𝓝 (0 : T), Subsingleton (F t) :=
    eventually_subsingleton_variableBasedDiscFibre hq i J hJ₀ hJ hconv hCJ p hp₀ hp
  by_contra H
  obtain ⟨s, hs, hprop⟩ := exists_seq_forall_of_frequently ((not_eventually.1 H).and_eventually (hn.and ht))
  let a (n : ℕ) : F (s n) := (hprop n).2.1.some
  choose u hu using fun n ↦ Quotient.exists_rep (a n).val
  have hue (n : ℕ) : (u n).map.val.eval ((u n).mark 0) = p (s n) := by
    change DiscModuli.eval 0 (Quotient.mk _ (u n)) = _
    rw [hu]
    exact (a n).property
  have hpLim : Tendsto (p ∘ s) atTop (𝓝 axialBasePoint) := by
    rw [← hp₀]
    exact hp.continuousAt.tendsto.comp hs
  obtain ⟨σ, R, hσ, hRm, hRU, hRj⟩ := triangle_maslovTwo_normalized_limit i (J ∘ s)
    (fun n ↦ hJ (s n)) (hconv s hs) (fun n ↦ (u n).map) (fun n ↦ (u n).class_eq)
    (fun n ↦ (u n).mark 0) (by simpa only [hue, Function.comp_def] using hpLim)
  let v (n : ℕ) := reparametrizeAtOne (u (σ n)) (R n)
  have hmark (n : ℕ) : (v n).mark 0 = triangleFirstMark := rfl
  have hev (n : ℕ) : (v n).map.val.eval ((v n).mark 0) = p (s (σ n)) :=
    (reparametrizeAtOne_first (u (σ n)) (R n) (hRm n)).trans (hue (σ n))
  have hcuts := eventually_existsUnique_movedDiscBoundary_cut i e he he₀ (s ∘ σ)
    (hs.comp hσ.tendsto_atTop) (fun n ↦ (v n).map.val) (hRU.mono fun _ h ↦ h.1) hRj
  obtain ⟨n, hcontact, hcut⟩ := (hRU.and hcuts).exists
  have hfin := card_secondBoundaryCut_of_unique_circle (v n) e (s (σ n)) hcut
  have hEquiv := basedSecondIncidenceEquiv_boundaryCut i (v n) (hmark n) (hev n)
    hcontact.2 (hprop (σ n)).2.2 (movedStableOne e (s (σ n)))
  exact (hprop (σ n)).1 ((Nat.card_congr hEquiv).trans hfin)

end JainFirst.PaperFaithful.Pearl2.Incidence
