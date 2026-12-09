module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryStableBreakCarrier
public import JainFirst.J0MarkedCompactness
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableBreakCarrier
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Disc

/-!
# Actual map, mark and ray convergence at the first trine entry

The first-entry source uses the fixed product structure and the fixed sheared
field. On a fixed integral Maslov-two class every actual configuration admits a
common source gauge to any other. This gives convergence of the actual maps,
the two transported boundary marks, all derivatives on the closed disc, and the
two entire half-trajectories.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Matrix Metric Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryNativeConvergence

open FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The actual source automorphism extends to the smooth Riemann sphere. Both the
closed disc and the original values on it are preserved by the extension. -/
theorem discAutomorphism_extends (f : DiscAutomorphism) :
    ∃ g : SphereAutomorphism,
      EqOn (fun z : ℂ ↦ g (z : OnePoint ℂ)) (fun z ↦ (f.toFun z : OnePoint ℂ)) closedDisc ∧
      g '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc) =
        (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc := by
  obtain ⟨c, a, ha⟩ := f.exists_blaschkeFactor
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(c : ℂ), -(c : ℂ) * (a : ℂ); -(starRingEnd ℂ) (a : ℂ), 1]
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - (starRingEnd ℂ) (a : ℂ) * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz a.norm_lt_one
  have hdet : A.det ≠ 0 := by
    have hd : A.det = (c : ℂ) * (1 - (starRingEnd ℂ) (a : ℂ) * (a : ℂ)) := by
      simp [A, Matrix.det_fin_two]
      ring
    rw [hd]
    exact mul_ne_zero (Circle.coe_ne_zero c) (hn (a : ℂ) a.norm_lt_one.le)
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
  let g : SphereAutomorphism := Diffeomorph.constSmul 𝓘(ℂ) ∞ G
  have hg : EqOn (fun z : ℂ ↦ g (z : OnePoint ℂ)) (fun z ↦ (f.toFun z : OnePoint ℂ)) closedDisc := by
    intro z hz
    have hd : G 1 0 * z + G 1 1 ≠ 0 := by
      change (-(starRingEnd ℂ) (a : ℂ)) * z + 1 ≠ 0
      rw [neg_mul, neg_add_eq_sub]
      exact hn z (mem_closedBall_zero_iff.1 hz)
    dsimp only [g]
    rw [Diffeomorph.constSmul_apply, OnePoint.smul_some_eq_ite, ite_eq_right hd]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    rw [ha hz]
    change ((c : ℂ) * z + -(c : ℂ) * (a : ℂ)) / (-(starRingEnd ℂ) (a : ℂ) * z + 1) =
      (c : ℂ) * blaschkeFactor (a : ℂ) z
    rw [blaschkeFactor_of_norm_lt_one a.norm_lt_one]
    simp only [neg_mul, neg_add_eq_sub]
    rw [← mul_div_assoc]
    congr 1
    ring
  refine ⟨g, hg, ?_⟩
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f.toFun z, f.mapsTo_closed hz, (hg hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hw := f.mapsTo_closed_inv hz
    exact ⟨(f.invFun z : OnePoint ℂ), ⟨f.invFun z, hw, rfl⟩,
      (hg hw).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (f.inverse.2 hz))⟩

theorem discAutomorphism_extends_inv {f : DiscAutomorphism} {g : SphereAutomorphism}
    (hg : EqOn (fun z : ℂ ↦ g (z : OnePoint ℂ)) (fun z ↦ (f.toFun z : OnePoint ℂ)) closedDisc)
    {z : ℂ} (hz : z ∈ closedDisc) : g.symm (z : OnePoint ℂ) = (f.invFun z : OnePoint ℂ) := by
  apply g.injective
  exact (g.apply_symm_apply _).trans ((hg (f.mapsTo_closed_inv hz)).trans
    (congrArg ((↑) : ℂ → OnePoint ℂ) (f.inverse.2 hz))).symm

private theorem class_quotient_eq {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (u v : Raw B) :
    (Quotient.mk _ u : FirstUnaryCarrier.ClassFibre B) = Quotient.mk _ v := by
  obtain ⟨i, hBi, _⟩ := v.maslovTwo_basis hμ
  subst B
  let := Incidence.twoMarkedIncidenceFibreUnique i
  exact (classEquivIncidence i).injective (Subsingleton.elim _ _)

/-- In a fixed Maslov-two class the actual first-entry configurations are in one
marked source orbit, and the two gradient rays are literal equalities of maps. -/
theorem common_gauge {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2)
    (u v : Raw B) : ∃ f : DiscAutomorphism,
      EqOn (u.disc.map.val ∘ f.toFun) v.disc.map.val closedDisc ∧
      (∀ m, f.invFun (u.disc.mark m) = v.disc.mark m) ∧
      u.output.curve = v.output.curve ∧ u.input.curve = v.input.curve := by
  have h := class_quotient_eq hμ v u
  obtain ⟨⟨f, hf, hm⟩, ho, hi⟩ := (Raw.reparametrization_iff v u).1 (Quotient.exact h)
  refine ⟨f, hf.symm, ?_, ho.symm, hi.symm⟩
  intro m
  rw [← hm m]
  exact f.inverse.1 (sphere_subset_closedBall (v.disc.mark m).property)

private theorem tendstoUniformlyOn_of_eqOn {α X : Type} [UniformSpace X]
    {u : ℕ → α → X} {v : α → X} {S : Set α} (h : ∀ n, EqOn (u n) v S) :
    TendstoUniformlyOn u v atTop S := by
  intro U hU
  exact Eventually.of_forall (fun n x hx ↦ by rw [h n hx]; exact refl_mem_uniformity hU)

/-- The actual two-marked form of native smooth no-bubble convergence. The maps
and marks use one common sequence of disc automorphisms. The half-ray maps
converge uniformly on their entire natural domains. -/
def ConvergesWithoutBubbles {B : IntegralTrineRelativeSecondHomology} (u : ℕ → Raw B) (v : Raw B) : Prop :=
  ∃ f : ℕ → DiscAutomorphism,
    TendstoUniformlyOn (fun n ↦ (u n).disc.map.val ∘ (f n).toFun) v.disc.map.val atTop closedDisc ∧
    (∀ (x : TrineProduct) (s : Set ℂ), IsCompact s →
      s ⊆ closedDisc ∩ v.disc.map.val ⁻¹' (extChartAt triangleModel x).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt triangleModel x ∘ (u n).disc.map.val ∘ (f n).toFun) closedDisc)
        (iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘ v.disc.map.val) closedDisc) atTop s) ∧
    (∀ m, Tendsto (fun n ↦ (f n).invFun ((u n).disc.mark m)) atTop (𝓝 (v.disc.mark m : ℂ))) ∧
    TendstoUniformly (fun n ↦ (u n).output.curve) v.output.curve atTop ∧
    TendstoUniformly (fun n ↦ (u n).input.curve) v.input.curve atTop

/-- Every sequence of actual configurations in the fixed integral class converges
geometrically to any representative of that same complete configuration orbit. -/
theorem convergesWithoutBubbles_of_fixedClass {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (u : ℕ → Raw B) (v : Raw B) : ConvergesWithoutBubbles u v := by
  choose f hf hmark hout hin using fun n ↦ common_gauge hμ (u n) v
  refine ⟨f, tendstoUniformlyOn_of_eqOn hf, ?_, ?_, ?_, ?_⟩
  · intro x s _ hs k
    apply tendstoUniformlyOn_of_eqOn
    intro n
    have h : EqOn (extChartAt triangleModel x ∘ (u n).disc.map.val ∘ (f n).toFun)
        (extChartAt triangleModel x ∘ v.disc.map.val) closedDisc :=
      fun _ hz ↦ congrArg (extChartAt triangleModel x) (hf n hz)
    exact (h.iteratedFDerivWithin k).mono (hs.trans inter_subset_left)
  · intro m
    exact tendsto_const_nhds.congr (fun n ↦ (hmark n m).symm)
  · rw [← tendstoUniformlyOn_univ]
    exact tendstoUniformlyOn_of_eqOn fun n _ _ ↦ congrFun (hout n) _
  · rw [← tendstoUniformlyOn_univ]
    exact tendstoUniformlyOn_of_eqOn fun n _ _ ↦ congrFun (hin n) _

/-- The classwise native marked-moduli coordinates converge in their existing
map-and-mark quotient topology. The representatives are the original actual discs. -/
theorem native_markedQuotient_tendsto {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (u : ℕ → Raw B) (v : Raw B) :
    Tendsto (fun n ↦ (Quotient.mk _ (u n).disc :
      DiscModuli (L := triangle) triangleProductStructure 2 B)) atTop (𝓝 (Quotient.mk _ v.disc)) := by
  apply tendsto_const_nhds.congr
  intro n
  have h := class_quotient_eq hμ v (u n)
  exact Quotient.sound ((Raw.reparametrization_iff v (u n)).1 (Quotient.exact h)).1

/-- The actual one-vertex native stable map underlying the same two-marked pearl.
Forgetting its second mark retains stability because the disc is nonconstant. -/
@[expose] def nativeStableTarget {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (v : Raw B) : StableMarkedDisc triangle triangleProductStructure :=
  ⟨(FirstUnaryStableTree.ofRaw hμ v).tree, by
    intro i hconst
    exfalso
    have hnc : v.disc.map.val.Nonconstant := by
      by_contra h
      have hzero := (triangleDisc_maslov_nonneg_and_zero_iff_constant
        triangleProductStructure_tames v.disc.map).2.mpr h
      rw [v.disc.class_eq, hμ] at hzero
      norm_num at hzero
    obtain ⟨x, hx⟩ := hconst
    obtain ⟨z, w, hz⟩ := hnc
    exact hz ((hx (z.val : OnePoint ℂ) ⟨z.val, z.property, rfl⟩).trans
      (hx (w.val : OnePoint ℂ) ⟨w.val, w.property, rfl⟩).symm)⟩

private theorem nativeStableTarget_smoothLocus {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (v : Raw B)
    (i : Fin ((nativeStableTarget hμ v).val.nodes + 1)) :
    (nativeStableTarget hμ v).val.smoothLocus i = closedDisc := by
  ext z
  rw [MarkedDiscTree.smoothLocus, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w, hw, he⟩, _⟩
    exact OnePoint.coe_injective he ▸ hw
  · intro hz
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    intro e
    have e' : Fin 0 ⊕ Fin 0 := e
    exact (Sum.elim Fin.elim0 Fin.elim0 e' : False).elim

/-- The original native stable-convergence relation holds with the same actual
sphere gauges preserving both ordered marks. The ray maps are unchanged and the
target retains the full relative class. -/
theorem nativeGromovConverges_of_fixedClass {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 2) (u : ℕ → Raw B) (v : Raw B) :
    DiscGromovConverges trineProductForm (fun n ↦ (u n).disc.map.val)
      (fun n ↦ (u n).disc.mark 0) (nativeStableTarget hμ v) ∧
    ∃ g : ℕ → SphereAutomorphism,
      (∀ n, g n '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc) =
        (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc) ∧
      (∀ n, EqOn (fun z : ℂ ↦ (u n).disc.map.val (((g n) (z : OnePoint ℂ)).elim 0 id))
        v.disc.map.val closedDisc) ∧
      (∀ n m, (g n).symm (((u n).disc.mark m : ℂ) : OnePoint ℂ) =
        ((v.disc.mark m : ℂ) : OnePoint ℂ)) ∧
      (∀ n, (u n).output.curve = v.output.curve ∧ (u n).input.curve = v.input.curve) ∧
      (nativeStableTarget hμ v).val.relClass = B := by
  choose f hMap hMark hOut hIn using fun n ↦ common_gauge hμ (u n) v
  choose g hExtend hDisc using fun n ↦ discAutomorphism_extends (f n)
  have hG (n : ℕ) :
      EqOn (fun z : ℂ ↦ (u n).disc.map.val (((g n) (z : OnePoint ℂ)).elim 0 id))
        v.disc.map.val closedDisc := by
    intro z hz
    exact (congrArg (fun w : OnePoint ℂ ↦ (u n).disc.map.val (w.elim 0 id))
      (hExtend n hz)).trans (hMap n hz)
  have hMarks (n : ℕ) (m : Fin 2) : (g n).symm (((u n).disc.mark m : ℂ) : OnePoint ℂ) =
      ((v.disc.mark m : ℂ) : OnePoint ℂ) :=
    (discAutomorphism_extends_inv (hExtend n) (sphere_subset_closedBall ((u n).disc.mark m).property)).trans
      (congrArg ((↑) : ℂ → OnePoint ℂ) (hMark n m))
  let T := (nativeStableTarget hμ v).val
  have hClass : T.relClass = B := FirstUnaryStableTree.ofRaw_relClass hμ v
  have hT (i : Fin (T.nodes + 1)) : T.smoothLocus i = closedDisc := nativeStableTarget_smoothLocus hμ v i
  refine ⟨?_, g, hDisc, hG, hMarks, fun n ↦ ⟨hOut n, hIn n⟩, hClass⟩
  refine ⟨fun _ n ↦ g n, fun _ _ n ↦ hDisc n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i S _ hS
    rw [hT i] at hS
    exact Eventually.of_forall (fun n z hz ↦ ⟨(f n).toFun z, (f n).mapsTo_closed (hS hz),
      (hExtend n (hS hz)).symm⟩)
  · intro i
    change TendstoLocallyUniformlyOn _ v.disc.map.val atTop (T.smoothLocus i) ∧ _
    rw [hT i]
    refine ⟨(tendstoUniformlyOn_of_eqOn hG).tendstoLocallyUniformlyOn, ?_⟩
    intro x S _ hS k
    apply tendstoUniformlyOn_of_eqOn
    intro n
    have h : EqOn (extChartAt triangleModel x ∘ fun z : ℂ ↦
        (u n).disc.map.val (((g n) (z : OnePoint ℂ)).elim 0 id))
        (extChartAt triangleModel x ∘ v.disc.map.val) closedDisc :=
      fun _ hz ↦ congrArg (extChartAt triangleModel x) (hG n hz)
    exact (h.iteratedFDerivWithin k).mono (hS.trans inter_subset_left)
  · intro i
    exact Fin.elim0 i
  · apply tendsto_const_nhds.congr
    intro n
    exact (hMarks n 0).symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [FirstUnaryStableTree.energy_eq_relativeArea, hClass, j0R4_triangleDisc_area_eq_relativeArea,
      (u n).disc.class_eq]
  · exact Eventually.of_forall (fun n ↦ (u n).disc.class_eq.trans hClass.symm)

private theorem single_tree_eq (T S : FirstUnaryStableTree.NativeTree)
    (hT : T.nodes = 0) (hS : S.nodes = 0) (hroot : T.component 0 = S.component 0)
    (hmark : (T.mark : OnePoint ℂ) = S.mark) : T = S := by
  obtain ⟨n, c, p, hp, f, hf, hb, hd, hs, he, hr, v, m, hm⟩ := T
  obtain ⟨n', c', p', hp', f', hf', hb', hd', hs', he', hr', v', m', hm'⟩ := S
  change n = 0 at hT
  change n' = 0 at hS
  subst n
  subst n'
  let : Subsingleton (Fin (0 + 1)) := ⟨fun i j ↦ Fin.ext
    ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)⟩
  have hc : c = c' := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hroot
  subst c'
  have hparent : p = p' := funext fun j ↦ j.elim0
  subst p'
  have hflags : f = f' := by
    funext e
    rcases e with j | j <;> exact j.elim0
  subst f'
  have hv : v = v' := Subsingleton.elim _ _
  subst v'
  have hmarks : m = m' := Subtype.ext hmark
  subst m'
  rfl

private def rawOfBrokenTree (U : FirstUnaryStableBreakCarrier.Tree)
    (hμ : trineRelativeMaslov U.tree.relClass = 2) : Raw U.tree.relClass :=
  (U.collapse hμ).recoverRaw hμ

private theorem nativeStableTarget_eq_brokenTree (U : FirstUnaryStableBreakCarrier.Tree)
    (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    (nativeStableTarget hμ (rawOfBrokenTree U hμ)).val = U.tree := by
  apply single_tree_eq _ _ rfl (U.nodes_eq_zero hμ)
  · exact ((U.collapse hμ).recoverRaw_root hμ).symm
  · exact ((U.collapse hμ).recoverRaw_marks hμ).1

/-- A fixed-class sequence of actual first-entry configurations converges to the
original native tree of any stable/broken target in that class. The original tree,
both marks, and both complete half-ray maps appear in the statement. -/
theorem nativeGromovConverges_to_brokenTree (U : FirstUnaryStableBreakCarrier.Tree)
    (hμ : trineRelativeMaslov U.tree.relClass = 2) (u : ℕ → Raw U.tree.relClass) :
    ∃ hstable : U.tree.Stable,
      DiscGromovConverges trineProductForm (fun n ↦ (u n).disc.map.val)
        (fun n ↦ (u n).disc.mark 0) ⟨U.tree, hstable⟩ ∧
      ∃ g : ℕ → SphereAutomorphism,
        (∀ n, g n '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc) =
          (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc) ∧
        (∀ n, EqOn (fun z : ℂ ↦ (u n).disc.map.val (((g n) (z : OnePoint ℂ)).elim 0 id))
          (fun z : ℂ ↦ (U.tree.component 0).toFun (z : OnePoint ℂ)) closedDisc) ∧
        (∀ n, (g n).symm (((u n).disc.mark 0 : ℂ) : OnePoint ℂ) = U.tree.mark ∧
          (g n).symm (((u n).disc.mark 1 : ℂ) : OnePoint ℂ) = U.inputMark) ∧
        (∀ n, (u n).output.curve = U.output.curve ∧ (u n).input.curve = U.input.curve) := by
  let v := rawOfBrokenTree U hμ
  have hEq : (nativeStableTarget hμ v).val = U.tree := nativeStableTarget_eq_brokenTree U hμ
  let hstable : U.tree.Stable := hEq ▸ (nativeStableTarget hμ v).property
  have hTarget : nativeStableTarget hμ v = ⟨U.tree, hstable⟩ := Subtype.ext hEq
  obtain ⟨hG, g, hDisc, hMaps, hMarks, hRays, _⟩ := nativeGromovConverges_of_fixedClass hμ u v
  rw [hTarget] at hG
  have hroot : U.tree.component 0 = .disc v.disc.map := (U.collapse hμ).recoverRaw_root hμ
  have hmark : ((v.disc.mark 0 : ℂ) : OnePoint ℂ) = U.tree.mark ∧
      ((v.disc.mark 1 : ℂ) : OnePoint ℂ) = U.inputMark := (U.collapse hμ).recoverRaw_marks hμ
  have hRay := (U.collapse hμ).recoverRaw_rays hμ
  have hSame := U.collapse_rays hμ
  refine ⟨hstable, hG, g, hDisc, ?_, ?_, ?_⟩
  · intro n z hz
    exact (hMaps n hz).trans (FirstUnaryStableTree.Tree.toFun_eq_disc hroot z).symm
  · intro n
    exact ⟨(hMarks n 0).trans hmark.1, (hMarks n 1).trans hmark.2⟩
  · intro n
    exact ⟨(hRays n).1.trans (hRay.1.trans hSame.1), (hRays n).2.trans (hRay.2.trans hSame.2)⟩

/-- The actual parametrized first-entry solutions, before passing to source orbits. -/
abbrev AllRaw := Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2}, Raw B.val

def orbit (u : AllRaw) : AllMaslovTwoFibre := ⟨u.1, Quotient.mk _ u.2⟩

private theorem orbit_eq_of_class_eq (u v : AllRaw) (h : u.1.val = v.1.val) : orbit u = orbit v := by
  obtain ⟨⟨A, hA⟩, a⟩ := u
  obtain ⟨⟨B, hB⟩, b⟩ := v
  change A = B at h
  subst B
  exact Sigma.ext rfl (heq_of_eq (class_quotient_eq hA a b))

/-- Native stable convergence determines the eventual exact geometric configuration
orbit, before any weighting or class collapse. -/
theorem nativeGromov_isolates (u : ℕ → AllRaw) (v : AllRaw)
    (h : DiscGromovConverges trineProductForm (fun n ↦ (u n).2.disc.map.val)
      (fun n ↦ (u n).2.disc.mark 0) (nativeStableTarget v.1.property v.2)) :
    ∀ᶠ n in atTop, orbit (u n) = orbit v := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := h
  have hv := FirstUnaryStableTree.ofRaw_relClass v.1.property v.2
  filter_upwards [he] with n hn
  exact orbit_eq_of_class_eq (u n) v ((u n).2.disc.class_eq.symm.trans (hn.trans hv))

private theorem exists_const_subseq (f : ℕ → Fin 3) :
    ∃ (σ : ℕ → ℕ) (i : Fin 3), StrictMono σ ∧ ∀ n, f (σ n) = i := by
  classical
  have h : ∃ i : Fin 3, ∃ᶠ n in atTop, f n = i := by
    by_contra hn
    have hN (i : Fin 3) : ∀ᶠ n in atTop, f n ≠ i :=
      not_not.mp (fun hF ↦ hn ⟨i, hF⟩)
    have hall : ∀ᶠ n in atTop, ∀ i : Fin 3, f n ≠ i := by
      simpa only [mem_univ, true_implies] using
        (Set.finite_univ : (univ : Set (Fin 3)).Finite).eventually_all.2
          (fun i _ ↦ hN i)
    obtain ⟨n, h⟩ := hall.exists
    exact h (f n) rfl
  obtain ⟨i, hi⟩ := h
  obtain ⟨σ, hσ, hconst⟩ := extraction_of_frequently_atTop hi
  exact ⟨σ, i, hσ, hconst⟩

private theorem class_transport {B C : IntegralTrineRelativeSecondHomology} (h : B = C) (a : Raw B) :
    (h ▸ a : Raw C).disc.map = a.disc.map ∧ (h ▸ a : Raw C).disc.mark = a.disc.mark ∧
    (h ▸ a : Raw C).output.curve = a.output.curve ∧ (h ▸ a : Raw C).input.curve = a.input.curve := by
  subst C
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Sequential compactness for the actual index-two first-entry solutions. The
chosen subsequence has a fixed integral class and converges in the native stable
disc relation. Both original half-trajectories agree at every stage. -/
theorem exists_native_stable_subseq (u : ℕ → AllRaw) :
    ∃ (σ : ℕ → ℕ) (v : AllRaw), StrictMono σ ∧
      (∀ n, (u (σ n)).1.val = v.1.val) ∧
      DiscGromovConverges trineProductForm (fun n ↦ (u (σ n)).2.disc.map.val)
        (fun n ↦ (u (σ n)).2.disc.mark 0) (nativeStableTarget v.1.property v.2) ∧
      (∀ n, (u (σ n)).2.output.curve = v.2.output.curve ∧ (u (σ n)).2.input.curve = v.2.input.curve) := by
  let k (n : ℕ) := ((u n).2.maslovTwo_basis (u n).1.property).exists.choose
  have hk (n : ℕ) : (u n).1.val = trineDiagonalBasis (k n) :=
    ((u n).2.maslovTwo_basis (u n).1.property).exists.choose_spec
  obtain ⟨σ, i, hσ, hi⟩ := exists_const_subseq k
  have he (n : ℕ) : (u (σ n)).1.val = trineDiagonalBasis i := (hk (σ n)).trans (congrArg _ (hi n))
  let a (n : ℕ) : Raw (trineDiagonalBasis i) := he n ▸ (u (σ n)).2
  let v : AllRaw := ⟨⟨trineDiagonalBasis i, trineRelativeMaslov_diagonalBasis i⟩, a 0⟩
  have hc (n : ℕ) := class_transport (he n) (u (σ n)).2
  have hMap (n : ℕ) : (a n).disc.map = (u (σ n)).2.disc.map := (hc n).1
  have hMark (n : ℕ) : (a n).disc.mark = (u (σ n)).2.disc.mark := (hc n).2.1
  have hMaps : (fun n ↦ (a n).disc.map.val) = (fun n ↦ (u (σ n)).2.disc.map.val) :=
    funext fun n ↦ congrArg Subtype.val (hMap n)
  have hMarks : (fun n ↦ (a n).disc.mark 0) = (fun n ↦ (u (σ n)).2.disc.mark 0) :=
    funext fun n ↦ congrArg (fun m : Fin 2 ↪ discBoundary ↦ m 0) (hMark n)
  obtain ⟨hG, g, _, _, _, hRays, _⟩ := nativeGromovConverges_of_fixedClass v.1.property a v.2
  rw [hMaps, hMarks] at hG
  refine ⟨σ, v, hσ, he, hG, fun n ↦ ?_⟩
  exact ⟨(hc n).2.2.1.symm.trans (hRays n).1, (hc n).2.2.2.symm.trans (hRays n).2⟩

private def rawStringData (a : FirstUnaryStrings.Fibre) :
    {r : Raw a.2.val.relClass // r.disc.map = (a.2.val.disc 0).representative.map ∧
      r.disc.mark = (a.2.val.disc 0).representative.mark ∧
      r.output.curve = a.2.val.output.curve ∧ r.input.curve = a.2.val.input.curve} := by
  obtain ⟨n, a, hμ⟩ := a
  have hn := a.intermediate_count_eq_zero hμ
  subst n
  let q := a.disc 0
  have hB : q.relClass = a.relClass := by
    change q.relClass = ∑ j : Fin 1, (a.disc j).relClass
    rw [Fin.sum_univ_one]
  let d : TwoMarkedDisc a.relClass := ⟨q.representative.map,
    q.representative.class_eq.trans hB, q.representative.mark⟩
  have he (j : Fin 2) : markedEval d j = q.eval j := q.representative_eval j
  refine ⟨⟨d, (he 0).symm ▸ a.output, (he 1).symm ▸ a.input⟩, rfl, rfl, ?_, ?_⟩
  · exact FirstUnaryStableTree.Tree.halfTrajectory_curve_transport (he 0).symm a.output
  · exact FirstUnaryStableTree.Tree.halfTrajectory_curve_transport (he 1).symm a.input

/-- The actual representatives used in the unbroken string fibre, with the
original parameterized outer rays and the actual sum of relative classes. -/
def rawOfString (a : FirstUnaryStrings.Fibre) : AllRaw :=
  ⟨⟨a.2.val.relClass, a.2.property⟩, (rawStringData a).val⟩

theorem rawOfString_data (a : FirstUnaryStrings.Fibre) :
    (rawOfString a).2.disc.map = (a.2.val.disc 0).representative.map ∧
    (rawOfString a).2.disc.mark = (a.2.val.disc 0).representative.mark ∧
    (rawOfString a).2.output.curve = a.2.val.output.curve ∧
    (rawOfString a).2.input.curve = a.2.val.input.curve := (rawStringData a).property

/-- The actual first-entry operation strings have native stable subsequences.
This is convergence of the literal component maps used by the string fibre. -/
theorem exists_string_native_stable_subseq (u : ℕ → FirstUnaryStrings.Fibre) :
    ∃ (σ : ℕ → ℕ) (v : AllRaw), StrictMono σ ∧
      (∀ n, (u (σ n)).2.val.relClass = v.1.val) ∧
      DiscGromovConverges trineProductForm
        (fun n ↦ ((u (σ n)).2.val.disc 0).representative.map.val)
        (fun n ↦ ((u (σ n)).2.val.disc 0).representative.mark 0) (nativeStableTarget v.1.property v.2) ∧
      (∀ n, (u (σ n)).2.val.output.curve = v.2.output.curve ∧
        (u (σ n)).2.val.input.curve = v.2.input.curve) := by
  obtain ⟨σ, v, hσ, hclass, hG, hRays⟩ := exists_native_stable_subseq (fun n ↦ rawOfString (u n))
  refine ⟨σ, v, hσ, hclass, ?_, ?_⟩
  · have hMap : (fun n ↦ (rawOfString (u (σ n))).2.disc.map.val) =
        fun n ↦ ((u (σ n)).2.val.disc 0).representative.map.val :=
      funext fun n ↦ congrArg Subtype.val (rawOfString_data (u (σ n))).1
    have hMark : (fun n ↦ (rawOfString (u (σ n))).2.disc.mark 0) =
        fun n ↦ ((u (σ n)).2.val.disc 0).representative.mark 0 :=
      funext fun n ↦ congrArg (fun m : Fin 2 ↪ discBoundary ↦ m 0) (rawOfString_data (u (σ n))).2.1
    change DiscGromovConverges trineProductForm (fun n ↦ (rawOfString (u (σ n))).2.disc.map.val)
      (fun n ↦ (rawOfString (u (σ n))).2.disc.mark 0) (nativeStableTarget v.1.property v.2) at hG
    rwa [hMap, hMark] at hG
  · intro n
    have h := (rawOfString_data (u (σ n))).2.2
    exact ⟨h.1.symm.trans (hRays n).1, h.2.symm.trans (hRays n).2⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryNativeConvergence
