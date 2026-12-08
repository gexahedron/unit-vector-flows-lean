module

public import JainFirst.Unconditional.FaceBuildingInjectivity.DiscAut
public import JainFirst.Unconditional.NativeStripConvergence.HalfPlane
public import JainFirst.Unconditional.DiscFaceBuildings.Face
public import JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Components transported by a sphere automorphism

Blueprint action `face-list--face-building-injectivity`.

A generated reparametrization of full buildings transports every component by a sphere automorphism
`σ` (its source, map, labelled sides and end points; `NativeStripConvergence.ReparamData`). This file
reads off what such a transport fixes on the three component types of the face buildings.

* `moduliPoint_eq_of_sphere`: a main component made from a configuration `u` (`configComponent`), sent
  by `σ` onto the main component of a configuration `u'` of the same fibre (source, map and end points),
  is the same native moduli point: `σ` restricts to a disc automorphism matching the punctures and the
  maps (`polygonReparametrization`), and the class is the published `FloerGeometry.classInvariant`.
* `fibre_eq_of_sphere`: a normalized representative of a Maslov-two evaluation-fibre element `a`, sent by
  `σ` onto a normalized representative of `a'` with `σ 1 = 1`, gives `a = a'` (same disc class by
  `Disc.relClass_reparametrize`, same marked quotient point).
* `side_eq_of_sphere`: a sphere automorphism fixing the two punctures of unary domains and mapping the
  punctured disc into the punctured disc keeps every boundary point on the arc of the same index. In the
  half-plane coordinate `upperGL` it is `w ↦ λ w` with `Re λ ≥ 0`, and the arcs are the two signs of the
  real axis (`NativeStripConvergence.side_upper`). The labels of the arcs are not used.
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FaceBuildingInjectivity

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.DiscFaceBuildings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Closed discs of polygon domains -/

/-- The closed disc is the punctured surface of a polygon domain together with its punctures. -/
theorem closedDisc_eq_surface_union {n : ℕ} (d : PolygonDomain n) :
    closedDisc = d.surface ∪ range d.puncture := by
  ext z
  constructor
  · intro hz
    by_cases hp : z ∈ range d.puncture
    · exact Or.inr hp
    · exact Or.inl ⟨hz, hp⟩
  · rintro (hz | ⟨i, rfl⟩)
    · exact hz.1
    · exact sphere_subset_closedBall (d.puncture_mem_discBoundary i)

/-- A sphere automorphism sending the punctured surface of `d` onto that of `d'` and each puncture of
`d` to the puncture of `d'` with the same index preserves the closed disc. -/
theorem image_closedDiscImage_of_surface {n : ℕ} {d d' : PolygonDomain n} {σ : SphereAutomorphism}
    (hs : σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface) =
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface)
    (hp : ∀ i, σ (d.puncture i : OnePoint ℂ) = (d'.puncture i : OnePoint ℂ)) :
    σ '' closedDiscImage = closedDiscImage := by
  have hpunct : σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' range d.puncture) =
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' range d'.puncture := by
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨d'.puncture i, ⟨i, rfl⟩, (hp i).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, ⟨d.puncture i, ⟨i, rfl⟩, rfl⟩, hp i⟩
  unfold closedDiscImage
  calc σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc)
      = σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' (d.surface ∪ range d.puncture)) := by
        rw [← closedDisc_eq_surface_union d]
    _ = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' (d'.surface ∪ range d'.puncture) := by
        rw [image_union, image_union, hs, hpunct, image_union]
    _ = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc := by
        rw [← closedDisc_eq_surface_union d']

/-! ### Main components -/

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- **A main component transported onto a main component of the same fibre is the same native moduli
point.** If a sphere automorphism `σ` sends the source of `configComponent u` onto that of
`configComponent u'`, the map of the first to the map of the second, and every end point to the end
point with the same index, then `u` and `u'` are reparametrizations of each other with the same class. -/
theorem moduliPoint_eq_of_sphere {n : ℕ} {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {u u' : D.Configurations X x z}
    (σ : SphereAutomorphism)
    (hsrc : σ '' (configComponent D J u).source D J = (configComponent D J u').source D J)
    (hmap : ∀ w ∈ (configComponent D J u).source D J,
      (configComponent D J u).map D J w = (configComponent D J u').map D J (σ w))
    (hend : ∀ k, ((configComponent D J u).endPoint D J k).map σ =
      (configComponent D J u').endPoint D J k) :
    moduliPoint D X x z u = moduliPoint D X x z u' := by
  obtain ⟨⟨d, w⟩, hw⟩ := u
  obtain ⟨⟨d', w'⟩, hw'⟩ := u'
  change σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface) =
    (fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface at hsrc
  have hp (i : Fin (n + 1)) : σ (d.puncture i : OnePoint ℂ) = (d'.puncture i : OnePoint ℂ) := by
    have h := hend i
    change (if h : (i : ℕ) < n + 1 then some (d.puncture ⟨i, h⟩ : OnePoint ℂ) else none).map σ =
      (if h : (i : ℕ) < n + 1 then some (d'.puncture ⟨i, h⟩ : OnePoint ℂ) else none) at h
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt, Option.map_some] at h
    exact Option.some_injective _ h
  have hK := image_closedDiscImage_of_surface hsrc hp
  set g := sphereDiscAut σ hK
  have hg (q : ℂ) (hq : q ∈ closedDisc) : σ (q : OnePoint ℂ) = ((g.toFun q : ℂ) : OnePoint ℂ) :=
    coe_sphereDiscAut hK hq
  have hgp (i : Fin (n + 1)) : g.toFun (d.puncture i) = d'.puncture i := by
    have h := (hg _ (sphere_subset_closedBall (d.puncture_mem_discBoundary i))).symm.trans (hp i)
    exact OnePoint.coe_injective h
  have heq : EqOn w.solution.toFun (w'.solution.toFun ∘ g.toFun) d.surface := by
    intro q hq
    have h := hmap (q : OnePoint ℂ) ⟨q, hq, rfl⟩
    rw [hg q hq.1] at h
    exact h
  have hrel : (polygonReparametrization (D.polygonData n X) (L ∘ FloerGeometry.sideLabels X)
      (D.endPaths X x z)).r (D.forgetExpansion X x z ⟨⟨d, w⟩, hw⟩)
        (D.forgetExpansion X x z ⟨⟨d', w'⟩, hw'⟩) := ⟨g, hgp, heq⟩
  unfold moduliPoint
  exact Quotient.sound ⟨hrel, FloerGeometry.classInvariant D n X x z _ _ hrel⟩

/-! ### Disc components -/

/-- **A normalized disc transported onto a normalized disc fixing the mark is the same fibre element.**
If a sphere automorphism `σ` preserves the closed disc, fixes `1` and sends the map of a normalized
representative `v` of a Maslov-two evaluation-fibre element `a` to the map of a normalized
representative `v'` of `a'` (on the closed disc, as disc components), then `a = a'`: the classes agree by
`Disc.relClass_reparametrize` and the marked quotient points agree through the restricted disc
automorphism. -/
theorem fibre_eq_of_sphere {l : O} {p : L l} {μ : DiscClass (L l) → ℤ}
    {a a' : MaslovTwoEvaluationFiber (J l) μ p} (v : NormalizedRep a) (v' : NormalizedRep a')
    (σ : SphereAutomorphism)
    (hsrc : σ '' (BuildingComponent.disc l v.val.map : BuildingComponent D J).source D J =
      (BuildingComponent.disc l v'.val.map : BuildingComponent D J).source D J)
    (hmap : ∀ w ∈ (BuildingComponent.disc l v.val.map : BuildingComponent D J).source D J,
      (BuildingComponent.disc l v.val.map : BuildingComponent D J).map D J w =
        (BuildingComponent.disc l v'.val.map : BuildingComponent D J).map D J (σ w))
    (h1 : σ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) :
    a = a' := by
  change σ '' closedDiscImage = closedDiscImage at hsrc
  set g := sphereDiscAut σ hsrc
  have hg (q : ℂ) (hq : q ∈ closedDisc) : σ (q : OnePoint ℂ) = ((g.toFun q : ℂ) : OnePoint ℂ) :=
    coe_sphereDiscAut hsrc hq
  have heq : EqOn v.val.map.val (v'.val.map.val ∘ g.toFun) closedDisc := by
    intro q hq
    have h := hmap (q : OnePoint ℂ) ⟨q, hq, rfl⟩
    rw [hg q hq] at h
    exact h
  have hg1 : g.toFun 1 = 1 := by
    have h := (hg 1 (by simp)).symm.trans h1
    exact OnePoint.coe_injective h
  obtain ⟨⟨B, hB⟩, m⟩ := a
  obtain ⟨⟨B', hB'⟩, m'⟩ := a'
  have hBB : B = B' := by
    have h1 := v.val.class_eq
    have h2 := v'.val.class_eq
    have h3 : v.val.map.val.relClass = (v'.val.map.val.reparametrize g).relClass :=
      V4.disc_relClass_eq_of_eqOn heq
    rw [Disc.relClass_reparametrize] at h3
    exact h1.symm.trans (h3.trans h2)
  subst hBB
  have hm : m.val = m'.val := by
    rw [← v.property.1, ← v'.property.1]
    refine Quotient.sound ⟨g, heq, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change g.toFun (v.val.mark 0 : ℂ) = (v'.val.mark 0 : ℂ)
    rw [v.property.2, v'.property.2, hg1]
  obtain rfl : m = m' := Subtype.ext hm
  rfl

/-! ### The arcs of unary domains -/

/-- A Möbius matrix fixing `0` and `∞` is a scaling. -/
theorem gl_smul_of_fix_zero_infty {g : GL (Fin 2) ℂ}
    (h0 : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hi : g • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty) (w : ℂ) :
    g • (w : OnePoint ℂ) = ((g 0 0 / g 1 1 * w : ℂ) : OnePoint ℂ) := by
  have h10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 hi
  rw [OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add] at h0
  have h11 : g 1 1 ≠ 0 := by
    intro h
    rw [ite_eq_left h] at h0
    exact OnePoint.coe_ne_infty _ h0.symm
  rw [ite_eq_right h11] at h0
  have h01 : g 0 1 = 0 := by
    have h := OnePoint.coe_injective h0
    rw [mul_zero, zero_add, div_eq_zero_iff] at h
    exact h.resolve_right h11
  rw [OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add, ite_eq_right h11, h01, add_zero]
  congr 1
  ring

/-- **A sphere automorphism matching the punctures of unary domains keeps the arcs.** Let `σ` send the
punctured disc of `d` into that of `d'` and the puncture `i` of `d` to the puncture `i` of `d'`. If `σ`
sends a point of the arc `d.side j` to a point of the arc `d'.side j'`, then `j = j'`. -/
theorem side_eq_of_sphere {d d' : PolygonDomain 1} {σ : SphereAutomorphism}
    (hs : MapsTo σ ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d.surface)
      ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' d'.surface))
    (hp : ∀ i : Fin 2, σ (d.puncture i : OnePoint ℂ) = (d'.puncture i : OnePoint ℂ))
    {j j' : Fin 2} {ζ ζ' : ℂ} (hζ : ζ ∈ d.side j) (hζ' : ζ' ∈ d'.side j')
    (he : σ (ζ : OnePoint ℂ) = (ζ' : OnePoint ℂ)) : j = j' := by
  set A := upperGL d
  set A' := upperGL d'
  set h := levelMatrix d' d σ
  have hsm (w : OnePoint ℂ) : h • w = A'⁻¹ • σ (A • w) := levelMatrix_smul d' d σ w
  have h0 : h • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hsm, upperGL_smul_zero, hp 1, inv_smul_eq_iff, upperGL_smul_zero]
  have hi : h • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [hsm, upperGL_smul_infty, hp 0, inv_smul_eq_iff, upperGL_smul_infty]
  set c : ℂ := h 0 0 / h 1 1
  have hc (w : ℂ) : h • (w : OnePoint ℂ) = ((c * w : ℂ) : OnePoint ℂ) :=
    gl_smul_of_fix_zero_infty h0 hi w
  -- the interior point `I` goes to the closed upper half plane
  have hre : 0 ≤ c.re := by
    have hI : 0 ≤ (Complex.I).im := by simp
    have hA := upperGL_smul_coe_of_im_nonneg d hI
    have hsurf := upperRead_mem_surface d hI Complex.I_ne_zero
    obtain ⟨ζ'', hζ'', he''⟩ := hs ⟨_, hsurf, rfl⟩
    have hq := unaryStripCoordinate_mem d' hζ''
    have hχ := unaryStripChart_coordinate d' hζ''
    have hinv := upperGL_inv_smul_chart d' hq
    rw [hχ] at hinv
    have hval : h • ((Complex.I : ℂ) : OnePoint ℂ) =
        ((stripExp (unaryStripCoordinate d' ζ'').1 (unaryStripCoordinate d' ζ'').2 : ℂ) :
          OnePoint ℂ) := by
      rw [hsm, hA, ← he'', hinv]
    rw [hc] at hval
    have hv := OnePoint.coe_injective hval
    have him := stripExp_im_nonneg (s := (unaryStripCoordinate d' ζ'').1) hq
    rw [← hv] at him
    simpa using him
  -- the two side points
  obtain ⟨t, ht, ht0, ht1⟩ := side_upper d j hζ
  obtain ⟨t', ht', ht0', ht1'⟩ := side_upper d' j' hζ'
  have hval : h • ((t : ℂ) : OnePoint ℂ) = ((t' : ℂ) : OnePoint ℂ) := by
    rw [hsm, ← ht, smul_inv_smul, he, ht']
  rw [hc] at hval
  have hv := congrArg Complex.re (OnePoint.coe_injective hval)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hv
  fin_cases j <;> fin_cases j'
  · rfl
  · exfalso
    have h1 := ht0 rfl
    have h2 := ht1' rfl
    nlinarith
  · exfalso
    have h1 := ht1 rfl
    have h2 := ht0' rfl
    nlinarith
  · rfl

end JainFirst.Unconditional.FaceBuildingInjectivity
