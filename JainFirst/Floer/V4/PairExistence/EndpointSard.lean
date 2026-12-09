module

public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all TauCeti.Geometry.Manifold.RegularValue

/-!
# Regular parameters for smooth endpoint coincidences

The universal incidence manifold is the transverse fibre product of the evaluation
family and the terminal map. Its dimension equals that of the parameter space when
the two boundary models together have the ambient dimension. A regular value of the
projection forces the fixed-parameter endpoint difference to have zero kernel.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {P A B M EP EA EB EM HP HA HB HM : Type}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HP] [TopologicalSpace HA] [TopologicalSpace HB] [TopologicalSpace HM]
  {IP : ModelWithCorners ℝ EP HP} {IA : ModelWithCorners ℝ EA HA}
  {IB : ModelWithCorners ℝ EB HB} {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [IP.Boundaryless] [IA.Boundaryless] [IB.Boundaryless] [I.Boundaryless]

omit [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EM]
  [IsManifold IP ∞ P] [IsManifold IA ∞ A] [IsManifold I ∞ M]
  [IP.Boundaryless] [IA.Boundaryless] [I.Boundaryless] in
private theorem mfderiv_fixedParameter_apply (F : P × A → M)
    (hF : ContMDiff (IP.prod IA) I ∞ F) (a : P) (x : A) (v : TangentSpace IA x) :
    mfderiv IA I (fun y ↦ F (a, y)) x v =
      mfderiv (IP.prod IA) I F (a, x) (0, v) := by
  have hi : MDifferentiableAt IA (IP.prod IA) (fun y : A ↦ (a, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp_apply x (hF.mdifferentiableAt (by simp) (x := (a, x))) hi v
  have he : mfderiv IA (IP.prod IA) (fun y : A ↦ (a, y)) x v = (0, v) := by
    change mfderiv IA (IP.prod IA) (fun y : A ↦ ((fun _ : A ↦ a) y, id y)) x v = (0, v)
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  exact h.trans (congrArg (mfderiv (IP.prod IA) I F (a, x)) he)

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EM]
  [IsManifold IA ∞ A] [IsManifold IB ∞ B]
  [IA.Boundaryless] [IB.Boundaryless] [I.Boundaryless] in
private theorem eq_of_mfderiv_endpointSub_eq_zero
    (f : A → M) (g : B → M) (x : A) (y : B) (hxy : f x = g y)
    (hf : MDifferentiableAt IA I f x) (hg : MDifferentiableAt IB I g y)
    (v : TangentSpace (IA.prod IB) (x, y))
    (hv : mfderiv (IA.prod IB) 𝓘(ℝ, EM)
      (fun p : A × B ↦ extChartAt I (g y) (f p.1) - extChartAt I (g y) (g p.2)) (x, y) v = 0) :
    mfderiv IA I f x v.1 = tangentSpaceCast I (g y) (f x) (mfderiv IB I g y v.2) := by
  let e := extChartAt I (g y)
  have he : MDifferentiableAt I 𝓘(ℝ, EM) e (g y) :=
    mdifferentiableAt_extChartAt (mem_chart_source HM _)
  have he' : MDifferentiableAt I 𝓘(ℝ, EM) e (f x) := hxy.symm ▸ he
  have hfst : MDifferentiableAt (IA.prod IB) IA Prod.fst (x, y) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (IA.prod IB) IB Prod.snd (x, y) := mdifferentiableAt_snd
  have hl := (he'.comp x hf).comp (x, y) hfst
  have hr := (he.comp y hg).comp (x, y) hsnd
  have hz : mvfderiv (IA.prod IB) ((e ∘ f) ∘ Prod.fst - (e ∘ g) ∘ Prod.snd)
      (x, y) v = 0 := hv
  rw [mvfderiv_sub hl hr, sub_apply,
    mvfderiv_comp_apply (x, y) (he'.comp x hf) hfst,
    mvfderiv_comp_apply (x, y) (he.comp y hg) hsnd,
    mfderiv_fst, mfderiv_snd] at hz
  change mvfderiv IA (e ∘ f) x v.1 - mvfderiv IB (e ∘ g) y v.2 = 0 at hz
  rw [mvfderiv_comp_apply x he' hf, mvfderiv_comp_apply y he hg] at hz
  have hchart (w : EM) : mvfderiv I e (g y) w = w := by
    rw [mvfderiv_apply_eq_mfderiv_apply, show mfderiv I 𝓘(ℝ, EM) e (g y) =
      ContinuousLinearMap.id ℝ EM from mfderiv_extChartAt_self]
    rfl
  have hchart' (w : EM) : mvfderiv I e (f x) w = w := by
    rw [hxy]
    exact hchart w
  change mfderiv IA I f x v.1 = mfderiv IB I g y v.2
  simpa only [hchart', hchart, sub_eq_zero] using hz

/-- A smooth submersive family of endpoints has a dense set of parameters for which
every actual coincidence has injective endpoint-difference derivative. -/
theorem dense_injective_mfderiv_endpointDifference
    [SecondCountableTopology P] [SecondCountableTopology A] [SecondCountableTopology B]
    (F : P × A → M) (g : B → M)
    (hF : ContMDiff (IP.prod IA) I ∞ F) (hg : ContMDiff IB I ∞ g)
    (hsub : ∀ z, Surjective (mfderiv (IP.prod IA) I F z))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EM) :
    Dense {a : P | ∀ p : A × B, F (a, p.1) = g p.2 →
      Injective (mfderiv (IA.prod IB) 𝓘(ℝ, EM)
        (fun q : A × B ↦ extChartAt I (g p.2) (F (a, q.1)) -
          extChartAt I (g p.2) (g q.2)) p)} := by
  have htrans (p : (P × A) × B) (_hp : F p.1 = g p.2) :
      (mfderiv (IP.prod IA) I F p.1).range ⊔
        (((tangentSpaceCast I (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IB I g p.2)).range = ⊤ := by
    rw [LinearMap.range_eq_top.2 (hsub p.1), top_sup_eq]
  let Z := {q : (P × A) × B // F q.1 = g q.2}
  let IZ := 𝓘(ℝ, Fin (finrank ℝ (EP × EA) + finrank ℝ EB - finrank ℝ EM) → ℝ)
  let : ChartedSpace _ Z := transverseFiberProductChartedSpace (by simp) hF hg htrans
  let : IsManifold IZ ∞ Z := isManifold_transverseFiberProduct (by simp) hF hg htrans
  let pr : Z → P × A := fun z ↦ z.1.1
  let π : Z → P := Prod.fst ∘ pr
  have hval : ContMDiff IZ ((IP.prod IA).prod IB) ∞ (Subtype.val : Z → (P × A) × B) :=
    (isSmoothEmbedding_coe_transverseFiberProduct (by simp) hF hg htrans).contMDiff
  have hpr : ContMDiff IZ (IP.prod IA) ∞ pr := hval.fst
  have hπ : ContMDiff IZ IP ∞ π := hpr.fst
  have hdim' : finrank ℝ (Fin (finrank ℝ (EP × EA) + finrank ℝ EB - finrank ℝ EM) → ℝ) =
      finrank ℝ EP := by
    simp only [Module.finrank_fin_fun, Module.finrank_prod]
    omega
  have hreg : Dense {a : P | IsRegularValue IZ IP π a} :=
    dense_isRegularValue hdim' (hπ.mdifferentiable (by simp))
  apply hreg.mono
  intro a ha p hp
  let z : Z := ⟨((a, p.1), p.2), hp⟩
  have hsurj : Surjective (mfderiv IZ IP π z) := by
    change IsRegularValue IZ IP π a at ha
    exact ha z rfl
  have hinj : Injective (mfderiv IZ IP π z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hsurj
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hf : MDifferentiableAt IA I (fun y ↦ F (a, y)) p.1 :=
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have ht := eq_of_mfderiv_endpointSub_eq_zero (fun y ↦ F (a, y)) g p.1 p.2 hp hf
    (hg.mdifferentiableAt (by simp)) v hv
  rw [mfderiv_fixedParameter_apply F hF] at ht
  obtain ⟨ξ, hξ₁, hξ₂⟩ := exists_mfderiv_eq_of_transverseFiberProduct
    (by simp) hF hg htrans z (0, v.1) v.2 ht
  have hπξ : mfderiv IZ IP π z ξ = 0 := by
    rw [show π = Prod.fst ∘ pr by rfl, mfderiv_comp_apply z mdifferentiableAt_fst
      (hpr.mdifferentiableAt (by simp)), mfderiv_fst]
    exact congrArg Prod.fst hξ₁
  have hξ : ξ = 0 := hinj (hπξ.trans (map_zero _).symm)
  subst ξ
  exact Prod.ext (by simpa using (congrArg Prod.snd hξ₁).symm) (by simpa using hξ₂.symm)

end JainFirst.Floer.V4
