module

public import JainFirst.DiagonalIndexDecomposition
public import JainFirst.TrineDiscIntersectionSign
public import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The local index of a sphere diagonal

In common sphere coordinates the two components have the form `(a, a + d)`. A homotopy
holds `d` fixed while making `a` constant. The resulting map factors through the local
homology of the complex plane at zero, where the holomorphic index is the analytic order.
The affine and inverted charts agree in their sign on the overlap. The explicit trine disc
fixes the sign relative to the project's round-sphere degree.
-/

public noncomputable section

open CategoryTheory Filter Metric Set TauCeti Topology
open scoped unitInterval

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
set_option quotPrecheck false in
local notation "liftedInt" => ModuleCat.of ℤ (ULift.{0} ℤ)

private abbrev SphereChart := OpenPartialHomeomorph (OnePoint ℂ) ℂ

private abbrev roundDiagonal := Set.diagonal UnitSphere

/-- Read a pair of maps into the Riemann sphere in round-sphere coordinates. -/
@[expose]
def roundSpherePair {X : Type} [TopologicalSpace X] (a b : C(X, OnePoint ℂ)) :
    C(X, UnitSphere × UnitSphere) :=
  let r : C(OnePoint ℂ, UnitSphere) :=
    ⟨OnePoint.homeomorphSphere, OnePoint.homeomorphSphere.continuous⟩
  (r.comp a).prodMk (r.comp b)

private def liftedDiagonalDegree : localHomology liftedInt roundDiagonal 2 ⟶ intCoeffs :=
  (integralRelativeHomologyIso offDiagonalPair 2).hom ≫ diagonalRelativeDegree

private def chartInverse (κ : SphereChart) (hκ : κ.target = univ) : C(ℂ, UnitSphere) :=
  ⟨fun z ↦ OnePoint.homeomorphSphere (κ.symm z),
    OnePoint.homeomorphSphere.continuous.comp
      (continuousOn_univ.1 (hκ ▸ κ.continuousOn_symm))⟩

private theorem chartInverse_injective (κ : SphereChart) (hκ : κ.target = univ) :
    Function.Injective (chartInverse κ hκ) := by
  intro z w h
  have h' := congrArg κ (OnePoint.homeomorphSphere.injective h)
  rwa [κ.right_inv (hκ.symm ▸ mem_univ z), κ.right_inv (hκ.symm ▸ mem_univ w)] at h'

private def chartPair {X : Type} [TopologicalSpace X] (κ : SphereChart)
    (hκ : κ.target = univ) (a d : C(X, ℂ)) : C(X, UnitSphere × UnitSphere) :=
  ((chartInverse κ hκ).comp a).prodMk ((chartInverse κ hκ).comp (a + d))

private theorem chartPair_mem_diagonal {X : Type} [TopologicalSpace X]
    (κ : SphereChart) (hκ : κ.target = univ) (a d : C(X, ℂ)) (x : X) :
    chartPair κ hκ a d x ∈ roundDiagonal ↔ d x = 0 := by
  change chartInverse κ hκ (a x) = chartInverse κ hκ (a x + d x) ↔ _
  rw [(chartInverse_injective κ hκ).eq_iff]
  exact ⟨fun e ↦ add_left_cancel (by simpa only [add_zero] using e.symm),
    fun e ↦ by simp [e]⟩

private theorem localHomologyMap_chartPair_eq {X : Type} [TopologicalSpace X] (κ : SphereChart)
    (hκ : κ.target = univ) (a b d : C(X, ℂ)) {S : Set X} (hS : d ⁻¹' {0} ⊆ S) :
    localHomologyMap liftedInt (chartPair κ hκ a d) (T := roundDiagonal)
      (fun x hx ↦ hS ((chartPair_mem_diagonal κ hκ a d x).1 hx)) 2 =
    localHomologyMap liftedInt (chartPair κ hκ b d) (T := roundDiagonal)
      (fun x hx ↦ hS ((chartPair_mem_diagonal κ hκ b d x).1 hx)) 2 := by
  let c (q : I × X) : ℂ := (1 - (q.1 : ℝ)) • a q.2 + (q.1 : ℝ) • b q.2
  have hc : Continuous c := by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (a.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (b.continuous.comp continuous_snd))
  let J := chartInverse κ hκ
  let F : C(I × X, UnitSphere × UnitSphere) :=
    (J.comp ⟨c, hc⟩).prodMk (J.comp ⟨fun q ↦ c q + d q.2,
      hc.add (d.continuous.comp continuous_snd)⟩)
  let H : (chartPair κ hκ a d).Homotopy (chartPair κ hκ b d) :=
    { toContinuousMap := F
      map_zero_left := fun x ↦ by
        change (J (c (0, x)), J (c (0, x) + d x)) = _
        simp [c, chartPair, J]
      map_one_left := fun x ↦ by
        change (J (c (1, x)), J (c (1, x) + d x)) = _
        simp [c, chartPair, J] }
  refine localHomologyMap_eq_of_homotopy liftedInt H (T := roundDiagonal)
    (fun t x hx hd ↦ hx (hS ?_)) _ _ 2
  have he : J (c (t, x)) = J (c (t, x) + d x) := hd
  exact add_left_cancel (by simpa only [add_zero] using (chartInverse_injective κ hκ he).symm)

private def normalDegree (κ : SphereChart) (hκ : κ.target = univ) (c : ℂ) : ℤ :=
  liftedDiagonalDegree
    (localHomologyMap liftedInt (chartPair κ hκ (ContinuousMap.const ℂ c) (.id ℂ))
      (S := {(0 : ℂ)}) (T := roundDiagonal)
      (fun x hx ↦ (chartPair_mem_diagonal κ hκ (ContinuousMap.const ℂ c) (.id ℂ) x).1 hx) 2
      (diskPlaneOrientation 0).val)

private theorem normalDegree_eq (κ : SphereChart) (hκ : κ.target = univ) (c d : ℂ) :
    normalDegree κ hκ c = normalDegree κ hκ d := by
  unfold normalDegree
  erw [localHomologyMap_chartPair_eq κ hκ (ContinuousMap.const ℂ c) (ContinuousMap.const ℂ d)
    (.id ℂ) (subset_refl _)]
  rfl

private theorem map_diskLocalOrientation_eq_order {U : Set ℂ} (hU : IsOpen U) {z : ℂ}
    (hz : z ∈ U) (d : C(U, ℂ)) (hd₀ : d ⟨z, hz⟩ = 0)
    (hd : d ⁻¹' {0} ⊆ {⟨z, hz⟩}) {φ : ℂ → ℂ} (hφ : ∀ w : U, φ w = d w)
    (hA : AnalyticAt ℂ φ z) :
    localHomologyMap liftedInt d (S := {⟨z, hz⟩}) (T := {(0 : ℂ)}) hd 2
      (diskLocalOrientation hU hz) =
      (analyticOrderNatAt φ z : ℤ) • (diskPlaneOrientation 0).val := by
  let : ChartedSpace ℂ U := TopologicalSpace.Opens.instChartedSpace ⟨U, hU⟩
  let x : U := ⟨z, hz⟩
  let o := diskPlaneOrientation
  let oU := o.comap hU.isOpenEmbedding_subtypeVal
  have h₀ : φ (x : ℂ) = 0 := (hφ x).trans hd₀
  have hi : oU.localIndex o d x = (analyticOrderNatAt φ z : ℤ) := by
    have h := o.localIndex_comap_eq_analyticOrderNatAt_sub
      (f := d) (x := x) hU.isOpenEmbedding_subtypeVal IsOpenEmbedding.id (.of_forall hφ) hA
    simpa only [oU, HomologicalOrientation.comap_id, id_eq, h₀, sub_zero] using h
  have ho : (oU x).val = diskLocalOrientation hU hz := by
    dsimp only [oU]
    rw [HomologicalOrientation.comap_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm,
      diskLocalOrientation]
  have hpre : d ⁻¹' {(0 : ℂ)} = {x} := subset_antisymm hd (singleton_subset_iff.2 hd₀)
  have hx : IsCompact ({x} : Set U) := isCompact_singleton
  have hc : IsCompact (d ⁻¹' {(0 : ℂ)}) := hpre ▸ hx
  have hE := Complex.finrank_real_complex
  have hmap := oU.localHomologyMap_fundamentalClassOn_preimage_singleton o hE d hc
  rw [oU.localDegree_eq_localIndex o hE hE d hpre, hi] at hmap
  have hr := oU.localHomologyRestriction_fundamentalClassOn_of_subset hE hx hc hd
  have hcomp := ConcreteCategory.congr_hom
    (localHomologyRestriction_comp_localHomologyMap liftedInt d hd (subset_refl _) 2)
    (oU.fundamentalClassOn hE hx)
  rw [ConcreteCategory.comp_apply, hr, oU.fundamentalClassOn_singleton, ho] at hcomp
  exact hcomp.symm.trans hmap

private theorem localDiagonalDegree_eq_order_mul {U : Set ℂ} (hU : IsOpen U) {z : ℂ}
    (hz : z ∈ U) (a b : C(U, OnePoint ℂ)) (κ : SphereChart) (hκ : κ.target = univ)
    (ha : ∀ w : U, a w ∈ κ.source) (hb : ∀ w : U, b w ∈ κ.source)
    (he : a ⟨z, hz⟩ = b ⟨z, hz⟩)
    (hS : (roundSpherePair a b) ⁻¹' roundDiagonal ⊆ {⟨z, hz⟩})
    {φ : ℂ → ℂ} (hφ : ∀ w : U, φ w = κ (b w) - κ (a w)) (hA : AnalyticAt ℂ φ z) :
    liftedDiagonalDegree
        (localHomologyMap liftedInt (roundSpherePair a b)
          (S := {⟨z, hz⟩}) (T := roundDiagonal) hS 2 (diskLocalOrientation hU hz)) =
      (analyticOrderNatAt φ z : ℤ) * normalDegree κ hκ (κ (a ⟨z, hz⟩)) := by
  let A : C(U, ℂ) :=
    ⟨fun w ↦ κ (a w), κ.continuousOn.comp_continuous a.continuous ha⟩
  let B : C(U, ℂ) :=
    ⟨fun w ↦ κ (b w), κ.continuousOn.comp_continuous b.continuous hb⟩
  let d := B - A
  let c := A ⟨z, hz⟩
  have hp : chartPair κ hκ A d = roundSpherePair a b := by
    ext w : 1
    change (OnePoint.homeomorphSphere (κ.symm (κ (a w))),
      OnePoint.homeomorphSphere (κ.symm (κ (a w) + (κ (b w) - κ (a w))))) = _
    have he' : κ (a w) + (κ (b w) - κ (a w)) = κ (b w) := by abel
    rw [he', κ.left_inv (ha w), κ.left_inv (hb w)]
    rfl
  have hd : d ⁻¹' {0} ⊆ {⟨z, hz⟩} := by
    intro w hw
    apply hS
    change roundSpherePair a b w ∈ roundDiagonal
    rw [← hp]
    exact (chartPair_mem_diagonal κ hκ A d w).2 hw
  have hd₀ : d ⟨z, hz⟩ = 0 := by
    change κ (b ⟨z, hz⟩) - κ (a ⟨z, hz⟩) = 0
    rw [he, sub_self]
  let g := chartPair κ hκ (ContinuousMap.const ℂ c) (.id ℂ)
  have hg : g ⁻¹' roundDiagonal ⊆ {0} :=
    fun w hw ↦ (chartPair_mem_diagonal κ hκ (ContinuousMap.const ℂ c) (.id ℂ) w).1 hw
  have hcomp : g.comp d = chartPair κ hκ (ContinuousMap.const U c) d := by
    ext : 1
    rfl
  have hφ' : ∀ w : U, φ w = d w := hφ
  have hmap := (localHomologyMap_comp liftedInt d g hd hg 2).trans
    (localHomologyMap_congr liftedInt hcomp _ 2)
  erw [localHomologyMap_congr liftedInt hp.symm hS,
    localHomologyMap_chartPair_eq κ hκ A (ContinuousMap.const U c) d hd, ← hmap]
  change liftedDiagonalDegree (localHomologyMap liftedInt g hg 2
    (localHomologyMap liftedInt d hd 2 (diskLocalOrientation hU hz))) = _
  rw [map_diskLocalOrientation_eq_order hU hz d hd₀ hd hφ' hA, map_zsmul, map_zsmul]
  exact zsmul_eq_mul _ _

private theorem roundSpherePair_mem_diagonal {X : Type} [TopologicalSpace X]
    (a b : C(X, OnePoint ℂ)) (w : X) :
    roundSpherePair a b w ∈ roundDiagonal ↔ a w = b w :=
  OnePoint.homeomorphSphere.injective.eq_iff

private theorem analyticOrderNatAt_eq_one_of_hasDerivAt {φ : ℂ → ℂ} {d z : ℂ}
    (hA : AnalyticAt ℂ φ z) (h₀ : φ z = 0) (hd : HasDerivAt φ d z) (hne : d ≠ 0) :
    analyticOrderNatAt φ z = 1 := by
  have h := hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ (hd.deriv ▸ hne)
  rw [analyticOrderNatAt, h]
  rfl

private theorem normalDegree_invChart :
    normalDegree OnePoint.invChart OnePoint.invChart_target 0 =
      normalDegree OnePoint.affineChart OnePoint.affineChart_target 0 := by
  let U := ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_ball
  have h₀ : (0 : ℂ) ∈ U := mem_ball_self zero_lt_one
  let a : C(U, OnePoint ℂ) := ContinuousMap.const U ((1 : ℂ) : OnePoint ℂ)
  let b : C(U, OnePoint ℂ) :=
    ⟨fun w ↦ ((1 + (w : ℂ) : ℂ) : OnePoint ℂ),
      OnePoint.continuous_coe.comp (continuous_const.add continuous_subtype_val)⟩
  have he : a ⟨0, h₀⟩ = b ⟨0, h₀⟩ := by simp [a, b]
  have hs : (roundSpherePair a b) ⁻¹' roundDiagonal ⊆ {⟨0, h₀⟩} := by
    intro w hw
    have h := (roundSpherePair_mem_diagonal a b w).1 hw
    have h' : (1 : ℂ) + w = 1 + 0 := by
      simpa only [add_zero] using (OnePoint.coe_injective h).symm
    exact Subtype.ext (add_left_cancel h')
  have ha (w : U) : a w ∈ OnePoint.affineChart.source := by simp [a]
  have hb (w : U) : b w ∈ OnePoint.affineChart.source := by simp [b]
  have hφ (w : U) : (w : ℂ) = OnePoint.affineChart (b w) - OnePoint.affineChart (a w) := by
    simp [a, b]
  have h₁ := localDiagonalDegree_eq_order_mul hU h₀ a b OnePoint.affineChart
    OnePoint.affineChart_target ha hb he hs (φ := id) hφ analyticAt_id
  have ho₁ := analyticOrderNatAt_eq_one_of_hasDerivAt analyticAt_id rfl
    (hasDerivAt_id (0 : ℂ)) one_ne_zero
  rw [ho₁, Nat.cast_one, one_mul, normalDegree_eq _ _ _ 0] at h₁
  have hai (w : U) : a w ∈ OnePoint.invChart.source := by simp [a]
  have hbi (w : U) : b w ∈ OnePoint.invChart.source := by
    have hne : (1 : ℂ) + (w : ℂ) ≠ 0 := by
      intro h
      have h' : (w : ℂ) = -1 := by linear_combination h
      have hlt := mem_ball_zero_iff.1 w.property
      rw [h', norm_neg, norm_one] at hlt
      exact (lt_irrefl _ hlt)
    simpa [b, OnePoint.coe_injective.eq_iff] using hne
  let φ (w : ℂ) := (1 + w)⁻¹ - 1
  have hφi (w : U) : φ w = OnePoint.invChart (b w) - OnePoint.invChart (a w) := by
    simp [φ, a, b]
  have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) 0 := analyticAt_const.add analyticAt_id
  have hAi : AnalyticAt ℂ φ 0 := (han.inv (by simp)).sub analyticAt_const
  have hder : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add 1
  have hderi : HasDerivAt φ (-1) 0 := by
    simpa [φ] using (hder.inv (by simp)).sub_const 1
  have ho₂ := analyticOrderNatAt_eq_one_of_hasDerivAt hAi (by simp [φ]) hderi
    (neg_ne_zero.mpr one_ne_zero)
  have h₂ := localDiagonalDegree_eq_order_mul hU h₀ a b OnePoint.invChart
    OnePoint.invChart_target hai hbi he hs hφi hAi
  rw [ho₂, Nat.cast_one, one_mul, normalDegree_eq _ _ _ 0] at h₂
  exact h₂.symm.trans h₁

private theorem onePoint_chartAt_target (p : OnePoint ℂ) : (chartAt ℂ p).target = univ := by
  induction p using OnePoint.rec <;> simp

private theorem normalDegree_chartAt (p : OnePoint ℂ) (c : ℂ) :
    normalDegree (chartAt ℂ p) (onePoint_chartAt_target p) c =
      normalDegree OnePoint.affineChart OnePoint.affineChart_target 0 := by
  rw [normalDegree_eq _ _ c 0]
  induction p using OnePoint.rec
  · simpa only [OnePoint.chartAt_infty] using normalDegree_invChart
  · simp only [OnePoint.chartAt_coe]

/-- The second coordinate minus the first, both read in the preferred chart at `a z`. -/
@[expose]
def sphereChartDifference (a b : ℂ → OnePoint ℂ) (z w : ℂ) : ℂ :=
  chartAt ℂ (a z) (b w) - chartAt ℂ (a z) (a w)

private theorem diagonalDiskDegree_eq_sum_orders_mul
    (F : diskBoundaryPair.{0} 2 ⟶ offDiagonalPair) (a b : C(ℂ, OnePoint ℂ))
    (hF : ∀ z : TopCat.disk.{0} 2,
      TopPair.Hom.fst F z = roundSpherePair a b (diskComplexParameter z))
    (hS : {z | a z = b z}.Finite) (hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1)
    (hA : ∀ z ∈ {z | a z = b z}, AnalyticAt ℂ (sphereChartDifference a b z) z) :
    diagonalRelativeDegree (TopPair.singularHomologyMap F intCoeffs 2 standardDiskClass) =
      ∑ z ∈ hS.toFinset, (analyticOrderNatAt (sphereChartDifference a b z) z : ℤ) *
        normalDegree OnePoint.affineChart OnePoint.affineChart_target 0 := by
  classical
  let S : Set ℂ := {z | a z = b z}
  let f := roundSpherePair a b
  have hf : f ⁻¹' roundDiagonal ⊆ S := fun z hz ↦ (roundSpherePair_mem_diagonal a b z).1 hz
  let g : TopPair.ofSubset (Sᶜ : Set (TopCat.of ℂ)) ⟶ offDiagonalPair :=
    TopPair.ofSubsetMap (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf))
  have hg : localHomologyMap intCoeffs f hf 2 = TopPair.singularHomologyMap g intCoeffs 2 :=
    localHomologyMap_def intCoeffs f hf 2
  have hFg : diskToComplexLocalPairAt hD ≫ g = F := by
    apply TopPair.hom_ext_of_fst
    have hg' : TopPair.Hom.fst g = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _
    rw [TopPair.Hom.fst_comp, hg']
    exact TopCat.ext fun z ↦
      (congrArg f (diskToComplexLocalPairAt_fst_apply hD z)).trans (hF z).symm
  let κ (z : ℂ) := chartAt ℂ (a z)
  let V (z : ℂ) := a ⁻¹' (κ z).source ∩ b ⁻¹' (κ z).source
  have hV (z : ℂ) : IsOpen (V z) :=
    ((κ z).open_source.preimage a.continuous).inter ((κ z).open_source.preimage b.continuous)
  let U (z : ℂ) := (S \ {z})ᶜ ∩ if z ∈ S then V z else univ
  have hU (z : ℂ) : IsOpen (U z) := by
    apply hS.sdiff.isClosed.isOpen_compl.inter
    split_ifs
    · exact hV z
    · exact isOpen_univ
  have hzU (z : ℂ) : z ∈ U z := by
    refine ⟨fun hz ↦ hz.2 rfl, ?_⟩
    split_ifs with hz
    · refine ⟨mem_chart_source ℂ _, ?_⟩
      change b z ∈ (κ z).source
      exact (show a z = b z from hz) ▸ mem_chart_source ℂ (a z)
    · exact mem_univ _
  have hUS (z w : ℂ) (hw : w ∈ U z) (hwS : w ∈ S) : w = z := by
    by_contra hne
    exact hw.1 ⟨hwS, hne⟩
  have h := congrArg (fun γ ↦ diagonalRelativeDegree γ)
    (diskHomologyMap_eq_sum_local f hS hD hf hU hzU hUS)
  rw [hg] at h
  erw [← TopPair.singularHomologyMap_comp, hFg, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hzS : z ∈ S := hS.mem_toFinset.1 hz
  let a' := a.restrict (U z)
  let b' := b.restrict (U z)
  have hVU (w : U z) : (w : ℂ) ∈ V z := by
    have hw := w.property.2
    simpa only [ite_eq_left hzS] using hw
  have hlocal : (roundSpherePair a' b') ⁻¹' roundDiagonal ⊆ {⟨z, hzU z⟩} := fun w hw ↦
    Subtype.ext (hUS z w.1 w.2 (hf hw))
  have hcomp := localDiagonalDegree_eq_order_mul (hU z) (hzU z) a' b' (κ z)
    (onePoint_chartAt_target (a z)) (fun w ↦ (hVU w).1) (fun w ↦ (hVU w).2) hzS hlocal
    (φ := sphereChartDifference a b z) (fun _ ↦ rfl) (hA z hzS)
  rw [normalDegree_chartAt] at hcomp
  exact hcomp

private theorem normalDegree_affineChart :
    normalDegree OnePoint.affineChart OnePoint.affineChart_target 0 = -1 := by
  let a : C(ℂ, OnePoint ℂ) :=
    ⟨fun z ↦ (trineDisc z).2.1, mdifferentiable_trineDisc.continuous.snd.fst⟩
  let b : C(ℂ, OnePoint ℂ) :=
    ⟨fun z ↦ (trineDisc z).2.2, mdifferentiable_trineDisc.continuous.snd.snd⟩
  let F := trineDiscPairMap ≫ trineDiagonalPairMap 0
  have hF (z : TopCat.disk.{0} 2) :
      TopPair.Hom.fst F z = roundSpherePair a b (diskComplexParameter z) := by
    dsimp only [F]
    rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst]
    rfl
  have hS : {z | a z = b z} = {0} := Set.ext trineDisc_finite_eq_iff
  have hfin : {z | a z = b z}.Finite := hS ▸ finite_singleton _
  have hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1 := hS ▸ singleton_subset_iff.2 (by simp)
  have hc : ∀ z, sphereChartDifference a b z = fun w ↦ (-2 * trineDiscScale) * w := by
    intro z
    funext w
    simp [sphereChartDifference, a, b, trineDisc]
    ring
  have hA (z : ℂ) : AnalyticAt ℂ (sphereChartDifference a b z) z := by
    rw [hc]
    exact analyticAt_const.mul analyticAt_id
  have horder : analyticOrderNatAt (sphereChartDifference a b 0) 0 = 1 := by
    rw [hc]
    have hd : HasDerivAt (fun w : ℂ ↦ (-2 * trineDiscScale) * w)
        (-2 * trineDiscScale) 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (-2 * trineDiscScale)
    exact analyticOrderNatAt_eq_one_of_hasDerivAt (analyticAt_const.mul analyticAt_id)
      (mul_zero _) hd
      (mul_ne_zero (by norm_num) trineDiscScale_ne_zero)
  have h := diagonalDiskDegree_eq_sum_orders_mul F a b hF hfin hD (fun z _ ↦ hA z)
  have hfin' : hfin.toFinset = {0} := by ext z; simp [hS]
  rw [hfin', Finset.sum_singleton, horder, Nat.cast_one, one_mul] at h
  rw [← h]
  have hsign := congrArg (fun g : intCoeffs ⟶ intCoeffs ↦ g (1 : ℤ))
    trineDiscClass_primary_diagonal_eq_neg
  simpa [F, standardDiskClass, TopPair.singularHomologyMap_comp, trineDiscClass,
    ConcreteCategory.comp_apply] using hsign

/-- The round diagonal degree of a disk with finitely many isolated holomorphic
coincidences is minus the sum of the analytic orders of its chart differences. -/
theorem diagonalRelativeDegree_eq_neg_sum_orders
    (F : diskBoundaryPair.{0} 2 ⟶ offDiagonalPair) (a b : C(ℂ, OnePoint ℂ))
    (hF : ∀ z : TopCat.disk.{0} 2,
      TopPair.Hom.fst F z = roundSpherePair a b (diskComplexParameter z))
    (hS : {z | a z = b z}.Finite) (hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1)
    (hA : ∀ z ∈ {z | a z = b z}, AnalyticAt ℂ (sphereChartDifference a b z) z) :
    diagonalRelativeDegree (TopPair.singularHomologyMap F intCoeffs 2 standardDiskClass) =
      -∑ z ∈ hS.toFinset, (analyticOrderNatAt (sphereChartDifference a b z) z : ℤ) := by
  rw [diagonalDiskDegree_eq_sum_orders_mul F a b hF hS hD hA, normalDegree_affineChart]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib]

end JainFirst
