module

public import JainFirst.EquatorTorusDisc
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# Boundary evaluation for the hemisphere discs

A disc and one boundary mark are reparametrized together. In each hemisphere
class, every such pair has a representative whose varying coordinate is the
standard hemisphere and whose mark is one. This identifies the quotient, with
its compact-open quotient topology, with the product torus by evaluation.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped BigOperators

namespace JainFirst.EquatorTorusDisc

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- A marked disc in a hemisphere class is a reparametrization of the standard disc
through its evaluation point. The reparametrization takes the mark to one. -/
theorem exists_marked_reparametrization (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hv : u.relClass = hemisphereClass v) (w : Circle) :
    ∃ f : ℂ → ℂ, IsEquatorDiskAutomorphism f ∧ f (w : ℂ) = 1 ∧
      EqOn u.map ((standardThrough v (u.boundaryValue w)).map ∘ f) (closedBall 0 1) := by
  obtain ⟨⟨c, a, he⟩, hc⟩ := u.exists_coordinate_normalForm v hv
  let p := u.boundaryValue w
  let d : Circle := if v.2 then (p v.1)⁻¹ else p v.1
  let f : ℂ → ℂ := (fun z ↦ ((d⁻¹ * c : Circle) : ℂ) * z) ∘ blaschkeFactor (a : ℂ)
  have hf : IsEquatorDiskAutomorphism f :=
    (isEquatorDiskAutomorphism_mul (d⁻¹ * c)).comp (isEquatorDiskAutomorphism_blaschkeFactor a)
  have hmap : EqOn u.map ((standardThrough v p).map ∘ f) (closedBall 0 1) := by
    intro z hz
    funext i
    change u i z = standardThrough v p i (f z)
    by_cases hi : i = v.1
    · subst i
      rw [he hz, Function.comp_apply, standardThrough, ite_eq_left rfl,
        EquatorDisc.standard_apply, EquatorDisc.standard_apply]
      change (hemisphereChart v.2).symm ((c : ℂ) * blaschkeFactor (a : ℂ) z) =
        (hemisphereChart v.2).symm ((d : ℂ) * f z)
      have hm : (d : ℂ) * f z = (c : ℂ) * blaschkeFactor (a : ℂ) z := by
        change (d : ℂ) * (((d⁻¹ * c : Circle) : ℂ) * blaschkeFactor (a : ℂ) z) = _
        simp [← mul_assoc, Circle.coe_ne_zero d]
      rw [hm]
    · obtain ⟨e, h⟩ := hc i hi
      have hw : (w : ℂ) ∈ closedBall 0 1 := sphere_subset_closedBall w.property
      have hp := congrFun (u.inclusion_boundaryValue w) i
      change ((p i : ℂ) : OnePoint ℂ) = u i (w : ℂ) at hp
      rw [h hw] at hp
      rw [h hz, standardThrough, ite_eq_right hi]
      exact hp.symm
  refine ⟨f, hf, ?_, hmap⟩
  have hvw := congrFun (hmap (sphere_subset_closedBall w.property)) v.1
  have hwp := congrFun (u.inclusion_boundaryValue w) v.1
  have hstd := congrFun ((standardThrough v p).inclusion_boundaryValue 1) v.1
  rw [boundaryValue_standardThrough] at hstd
  have heval : standardThrough v p v.1 (f w) = standardThrough v p v.1 1 :=
    hvw.symm.trans (hwp.symm.trans hstd)
  rw [standardThrough, ite_eq_left rfl, EquatorDisc.standard_apply, EquatorDisc.standard_apply]
    at heval
  have hcoord := congrArg (hemisphereChart v.2) heval
  simp only [hemisphereChart_apply_symm, mul_one] at hcoord
  exact mul_left_cancel₀ (Circle.coe_ne_zero d) (hcoord.trans (mul_one (d : ℂ)).symm)

/-- The parametrized discs of one hemisphere class with a single boundary mark. -/
abbrev MarkedHemisphereDiscs (v : Fin n × Bool) :=
  {x : EquatorTorusDisc n × Circle // x.1.relClass = hemisphereClass v}

/-- Reparametrization of marked discs by a boundary-preserving holomorphic automorphism. -/
def MarkedReparametrization {v : Fin n × Bool} (x y : MarkedHemisphereDiscs v) : Prop :=
  ∃ f : ℂ → ℂ, IsEquatorDiskAutomorphism f ∧ f (x.val.2 : ℂ) = (y.val.2 : ℂ) ∧
    EqOn x.val.1.map (y.val.1.map ∘ f) (closedBall 0 1)

/-- Two marked discs in the same hemisphere class are reparametrizations of each other
exactly when their boundary evaluations agree. -/
theorem markedReparametrization_iff_boundaryValue_eq {v : Fin n × Bool}
    (x y : MarkedHemisphereDiscs v) :
    MarkedReparametrization x y ↔
      x.val.1.boundaryValue x.val.2 = y.val.1.boundaryValue y.val.2 := by
  constructor
  · rintro ⟨f, _, hm, he⟩
    have hf := he (sphere_subset_closedBall x.val.2.property)
    change x.val.1.map x.val.2 = y.val.1.map (f x.val.2) at hf
    rw [hm, ← inclusion_boundaryValue, ← inclusion_boundaryValue] at hf
    apply (equatorTorusHomeomorph n).injective
    exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using hf)
  · intro h
    obtain ⟨f, hf, hfm, hfx⟩ := x.val.1.exists_marked_reparametrization v x.property x.val.2
    obtain ⟨g, hg, hgm, hgy⟩ := y.val.1.exists_marked_reparametrization v y.property y.val.2
    obtain ⟨g', hgs, hg's, hleft, hright⟩ := hg
    have hg' : IsEquatorDiskAutomorphism g' := ⟨g, hg's, hgs, hright, hleft⟩
    refine ⟨g' ∘ f, hg'.comp hf, ?_, ?_⟩
    · change g' (f (x.val.2 : ℂ)) = (y.val.2 : ℂ)
      rw [hfm, ← hgm]
      exact hleft (sphere_subset_closedBall y.val.2.property)
    · intro z hz
      have hfz := hf.mapsTo_closedBall hz
      have hg'z := hg'.mapsTo_closedBall hfz
      have he := hgy hg'z
      change y.val.1.map (g' (f z)) =
        (standardThrough v (y.val.1.boundaryValue y.val.2)).map (g (g' (f z))) at he
      rw [hright hfz] at he
      exact (hfx hz).trans ((congrArg (fun p ↦ (standardThrough v p).map (f z)) h).trans he.symm)

/-- The setoid of marked discs in one hemisphere class, using boundary evaluation. -/
@[expose] def markedHemisphereSetoid (v : Fin n × Bool) : Setoid (MarkedHemisphereDiscs v) :=
  Setoid.ker fun x ↦ x.val.1.boundaryValue x.val.2

/-- The set of one-boundary-marked discs modulo holomorphic reparametrization in the
given hemisphere class. -/
@[expose] def MarkedHemisphereModuli (v : Fin n × Bool) := Quotient (markedHemisphereSetoid v)

/-- The moduli class of a marked disc. -/
@[expose] def MarkedHemisphereModuli.mk {v : Fin n × Bool} (x : MarkedHemisphereDiscs v) :
    MarkedHemisphereModuli v := Quotient.mk (markedHemisphereSetoid v) x

/-- Equality in the moduli space is exactly reparametrization. -/
theorem MarkedHemisphereModuli.mk_eq_mk_iff {v : Fin n × Bool}
    (x y : MarkedHemisphereDiscs v) :
    MarkedHemisphereModuli.mk x = MarkedHemisphereModuli.mk y ↔
      MarkedReparametrization x y :=
  ⟨fun h ↦ (markedReparametrization_iff_boundaryValue_eq x y).2
      (@Quotient.exact _ (markedHemisphereSetoid v) x y h),
    fun h ↦ @Quotient.sound _ (markedHemisphereSetoid v) x y
      ((markedReparametrization_iff_boundaryValue_eq x y).1 h)⟩

private def standardMarked (v : Fin n × Bool) (p : Fin n → Circle) : MarkedHemisphereDiscs v :=
  ⟨(standardThrough v p, 1), relClass_standardThrough v p⟩

/-- Boundary evaluation on the quotient is bijective in each hemisphere class. -/
def hemisphereEvaluationEquiv (v : Fin n × Bool) :
    MarkedHemisphereModuli v ≃ (Fin n → Circle) where
  toFun := Quotient.lift (fun x ↦ x.val.1.boundaryValue x.val.2) (fun _ _ h ↦ h)
  invFun p := MarkedHemisphereModuli.mk (standardMarked v p)
  left_inv := Quotient.ind fun x ↦ @Quotient.sound _ (markedHemisphereSetoid v)
    (standardMarked v (x.val.1.boundaryValue x.val.2)) x (boundaryValue_standardThrough v _)
  right_inv p := boundaryValue_standardThrough v p

/-- On a marked representative, evaluation is evaluation of the original disc at its mark. -/
@[simp] theorem hemisphereEvaluationEquiv_mk {v : Fin n × Bool} (x : MarkedHemisphereDiscs v) :
    hemisphereEvaluationEquiv v (MarkedHemisphereModuli.mk x) =
      x.val.1.boundaryValue x.val.2 := by
  unfold hemisphereEvaluationEquiv
  rfl

/-- Each point of the torus has exactly one moduli class over it in the given hemisphere. -/
def hemisphereEvaluationFibreEquiv (v : Fin n × Bool) (p : Fin n → Circle) :
    {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ :=
    ⟨(hemisphereEvaluationEquiv v).symm p, (hemisphereEvaluationEquiv v).apply_symm_apply p⟩
  left_inv m := Subtype.ext ((hemisphereEvaluationEquiv v).injective
    (by simpa using m.property.symm))
  right_inv _ := rfl

private abbrev Disk := ↥(closedBall (0 : ℂ) 1)

/-- Restrict a parametrized marked disc to the closed disc and retain its boundary mark. -/
@[expose] def markedHemisphereParametrization {v : Fin n × Bool} (x : MarkedHemisphereDiscs v) :
    C(↥(closedBall (0 : ℂ) 1), Fin n → OnePoint ℂ) × Circle :=
  (⟨x.val.1.map ∘ Subtype.val, continuous_pi fun i ↦ ((x.val.1 i).continuousOn.comp_continuous
    continuous_subtype_val Subtype.property)⟩, x.val.2)

instance (v : Fin n × Bool) : TopologicalSpace (MarkedHemisphereDiscs v) :=
  TopologicalSpace.induced markedHemisphereParametrization inferInstance

instance (v : Fin n × Bool) : TopologicalSpace (MarkedHemisphereModuli v) :=
  inferInstanceAs (TopologicalSpace (Quotient (markedHemisphereSetoid v)))

private def markInDisk (w : Circle) : Disk := ⟨w, sphere_subset_closedBall w.property⟩

private theorem continuous_markedEvaluation (v : Fin n × Bool) :
    Continuous (fun x : MarkedHemisphereDiscs v ↦ x.val.1.boundaryValue x.val.2) := by
  have hmap : Continuous (markedHemisphereParametrization (v := v)) := continuous_induced_dom
  have hm : Continuous markInDisk := continuous_subtype_val.subtype_mk _
  have he : Continuous (fun x : MarkedHemisphereDiscs v ↦ x.val.1.map x.val.2) :=
    continuous_eval.comp (hmap.fst.prodMk (hm.comp hmap.snd))
  have hsub := he.subtype_mk (fun x : MarkedHemisphereDiscs v ↦
    show x.val.1.map x.val.2 ∈ equatorTorus n from
      ⟨x.val.1.boundaryValue x.val.2, inclusion_boundaryValue _ _⟩)
  convert (equatorTorusHomeomorph n).symm.continuous.comp hsub using 1
  funext x
  apply (equatorTorusHomeomorph n).injective
  rw [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact Subtype.ext ((coe_equatorTorusHomeomorph_apply n _).trans (inclusion_boundaryValue _ _))

private theorem continuous_standardMarked (v : Fin n × Bool) : Continuous (standardMarked v) := by
  apply continuous_induced_rng.2
  apply Continuous.prodMk _ continuous_const
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun q : (Fin n → Circle) × Disk ↦ standardThrough v q.1 i q.2)
  by_cases h : i = v.1
  · have hd : Continuous (fun p : Fin n → Circle ↦
        if v.2 then (p i)⁻¹ else p i) := by
      cases v.2
      · exact continuous_apply i
      · exact continuous_inv.comp (continuous_apply i)
    have hm : Continuous (fun q : (Fin n → Circle) × Disk ↦
        ((if v.2 then (q.1 i)⁻¹ else q.1 i : Circle) : ℂ) * (q.2 : ℂ)) :=
      ((continuous_subtype_val.comp hd).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    simp only [standardThrough, ite_eq_left h, EquatorDisc.standard_apply]
    exact (mdifferentiable_hemisphereChart_symm v.2).continuous.comp hm
  · have hc : Continuous (fun q : (Fin n → Circle) × Disk ↦ ((q.1 i : ℂ) : OnePoint ℂ)) :=
      OnePoint.continuous_coe.comp (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_fst))
    simpa only [standardThrough, ite_eq_right h, EquatorDisc.const] using hc

/-- The marked quotient with its compact-open quotient topology is identified with
the equator torus by evaluation. -/
def hemisphereEvaluationHomeomorph (v : Fin n × Bool) :
    MarkedHemisphereModuli v ≃ₜ (Fin n → Circle) where
  toEquiv := hemisphereEvaluationEquiv v
  continuous_toFun := (continuous_markedEvaluation v).quotient_lift
    (s := markedHemisphereSetoid v) (fun _ _ h ↦ h)
  continuous_invFun := (continuous_quotient_mk' (s := markedHemisphereSetoid v)).comp
    (continuous_standardMarked v)

/-- Boundary evaluation has degree one when the moduli space is oriented by the
standard-disc parametrization. -/
theorem hemisphereEvaluation_degree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E (Fin n → Circle)]
    (o : HomologicalOrientation (Fin n → Circle) E n) (hdim : Module.finrank ℝ E = n)
    (v : Fin n × Bool) :
    let e := hemisphereEvaluationHomeomorph v
    letI : T2Space (MarkedHemisphereModuli v) := e.isEmbedding.t2Space
    letI : ChartedSpace E (MarkedHemisphereModuli v) := e.symm.chartedSpace
    (o.comap e.isOpenEmbedding).degree o hdim (e : C(MarkedHemisphereModuli v, Fin n → Circle)) =
      1 := by
  dsimp only
  let e := hemisphereEvaluationHomeomorph v
  let : T2Space (MarkedHemisphereModuli v) := e.isEmbedding.t2Space
  let : ChartedSpace E (MarkedHemisphereModuli v) := e.symm.chartedSpace
  let f : C(MarkedHemisphereModuli v, Fin n → Circle) := e
  change (o.comap e.isOpenEmbedding).degree o hdim f = 1
  rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ⟨1⟩]
  have he : (ContinuousMap.id (Fin n → Circle)).comp f = f := rfl
  have hr : (ContinuousMap.id (Fin n → Circle)) ⁻¹' {((⟨1⟩ : Nonempty (Fin n → Circle))).some} ⊆
      range f := by
    rw [show range f = univ from e.surjective.range_eq]
    exact subset_univ _
  have h := o.localDegree_comap_comp o hdim hdim e.isOpenEmbedding _ hr
  rw [he] at h
  exact h.trans (o.localDegree_id hdim _)

end JainFirst.EquatorTorusDisc
