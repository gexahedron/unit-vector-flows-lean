module

public import JainFirst.RelativeLineWinding
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import all JainFirst.RelativeLineWinding

/-!
# Naturality of the winding-normalized Thom pairing

A continuous complex-linear isomorphism on each fibre preserves the
positive winding normalization. Thus the relative integer can be read in
any isomorphic complex line bundle, including determinant lines obtained
by regrouping or transporting tangent factors.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module TauCeti
open TauCeti.VectorBundleOrientation

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

private theorem complexLocalClass_invariant (a : ℂ ≃L[ℂ] ℂ)
    (n : ℕ) (u : complexPuncturedPair.singularCohomology Zₘ ℤ Zₘ n) :
    TopPair.singularCohomologyMap (a.restrictScalars ℝ).complZeroPairIso.hom n u = u := by
  have hpos : 0 < ((a.restrictScalars ℝ) : ℂ →L[ℝ] ℂ).det :=
    (Orientation.map_eq_iff_det_pos (complexOrientation ℂ)
      (a.toLinearEquiv.restrictScalars ℝ) (by simp [Complex.finrank_real_complex])).mp
        a.toLinearEquiv.map_complexOrientation_self
  rw [ContinuousLinearEquiv.complZeroPairIso_hom,
    singularCohomologyMap_continuousLinearMap_compl_zero]
  simp [sign_pos hpos]

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
  {E : B → Type} {E' : B' → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, IsScalarTower ℝ ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [TopologicalSpace (TotalSpace ℂ E')] [∀ b, TopologicalSpace (E' b)]
  [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)]
  [∀ b, IsScalarTower ℝ ℂ (E' b)] [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E
local instance : VectorBundle ℝ ℂ E' := VectorBundle.restrictScalars ℝ ℂ ℂ E'

variable (g : C(B', B)) (φ : ∀ b, E' b ≃L[ℂ] E (g b))
  (hφ : Continuous fun v : TotalSpace ℂ E' ↦ TotalSpace.mk' ℂ (g v.proj) (φ v.proj v.2))

/-- The underlying real-linear fibre equivalence. -/
def complexLineRealFibreEquiv (b : B') : E' b ≃L[ℝ] E (g b) :=
  { (φ b).toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := (φ b).continuous
    continuous_invFun := (φ b).symm.continuous }

/-- The map of Thom pairs induced by an actual complex bundle isomorphism over a base map. -/
def complexLineThomPairMap : thomPair ℂ E' ⟶ thomPair ℂ E :=
  thomPairMapOfFiberwise (F := ℂ) (F' := ℂ) (E := E) (E' := E')
    (g := g) (φ := complexLineRealFibreEquiv g φ) hφ

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E'] in
@[simp]
theorem complexLineThomPairMap_fst_apply (v : TotalSpace ℂ E') :
    TopPair.Hom.fst (complexLineThomPairMap g φ hφ) v =
      TotalSpace.mk' ℂ (g v.proj) (φ v.proj v.2) := by
  exact thomPairMapOfFiberwise_fst_apply (g := g) (φ := complexLineRealFibreEquiv g φ) hφ v

private theorem windingThomClassRank_naturality :
    TopPair.singularCohomologyMap (complexLineThomPairMap g φ hφ) (finrank ℝ ℂ)
      (windingThomClassRank (E := E)) = windingThomClassRank (E := E') := by
  apply TauCeti.singularCohomology_thomPair_ext
  intro b
  let e := trivializationAt ℂ E (g b)
  let e' := trivializationAt ℂ E' b
  let hb : g b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g b)
  let hb' : b ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  let a := (e'.continuousLinearEquivAt ℂ b hb').symm.trans
    ((φ b).trans (e.continuousLinearEquivAt ℂ (g b) hb))
  have htarget := singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
    (VectorBundleOrientation.complex ℂ E)
    (hι := by simp [Complex.finrank_real_complex]) (ω := complexOrientation ℂ)
    (g := complexWindingClassRank) e hb
    (VectorBundleOrientation.mapOrientation_complex ℂ E e hb)
  have hsource := singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
    (VectorBundleOrientation.complex ℂ E')
    (hι := by simp [Complex.finrank_real_complex]) (ω := complexOrientation ℂ)
    (g := complexWindingClassRank) e' hb'
    (VectorBundleOrientation.mapOrientation_complex ℂ E' e' hb')
  change TopPair.singularCohomologyMap (fiberThomPairMap ℂ E' b) _
    (TopPair.singularCohomologyMap
      (thomPairMapOfFiberwise (F := ℂ) (F' := ℂ) (E := E) (E' := E')
        (g := g) (φ := complexLineRealFibreEquiv g φ) hφ) _ _) = _
  unfold windingThomClassRank
  rw [← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairMap_comp_thomPairMapOfFiberwise,
    TopPair.singularCohomologyMap_comp_apply, htarget, hsource,
    ← TopPair.singularCohomologyMap_comp_apply]
  have hcomp : (complexLineRealFibreEquiv g φ b).complZeroPairIso.hom ≫
      (e.continuousLinearEquivAt ℝ (g b) hb).complZeroPairIso.hom =
    (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom ≫
      (a.restrictScalars ℝ).complZeroPairIso.hom := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro x
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app,
      ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
    change e.continuousLinearEquivAt ℂ (g b) hb (φ b x) =
      a (e'.continuousLinearEquivAt ℂ b hb' x)
    dsimp only [a]
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp, TopPair.singularCohomologyMap_comp_apply, complexLocalClass_invariant]

/-- Complex bundle isomorphisms preserve the positive winding-normalized Thom class. -/
theorem complexLineWindingThomClass_naturality :
    TopPair.singularCohomologyMap (complexLineThomPairMap g φ hφ) 2
      (complexLineWindingThomClass (E := E)) = complexLineWindingThomClass (E := E') := by
  have hnat (n : ℕ) (h : finrank ℝ ℂ = n)
      (x : (thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ (finrank ℝ ℂ))
      (y : (thomPair ℂ E').singularCohomology Zₘ ℤ Zₘ (finrank ℝ ℂ))
      (he : TopPair.singularCohomologyMap (complexLineThomPairMap g φ hφ) _ x = y) :
      TopPair.singularCohomologyMap (complexLineThomPairMap g φ hφ) n
        (cast (congrArg (fun k : ℕ ↦ ↥((thomPair ℂ E).singularCohomology Zₘ ℤ Zₘ k)) h) x) =
      cast (congrArg (fun k : ℕ ↦ ↥((thomPair ℂ E').singularCohomology Zₘ ℤ Zₘ k)) h) y := by
    subst n
    exact he
  exact hnat 2 Complex.finrank_real_complex _ _ (windingThomClassRank_naturality g φ hφ)

/-- The integer Thom pairing is unchanged by an actual complex bundle isomorphism. -/
theorem complexLineThomWinding_naturality :
    TopPair.singularHomologyMap (complexLineThomPairMap g φ hφ) Zₘ 2 ≫
      complexLineThomWinding (E := E) = complexLineThomWinding (E := E') := by
  rw [complexLineThomWinding, ← TopPair.singularKronecker_naturality,
    complexLineWindingThomClass_naturality, complexLineThomWinding]

/-- Transporting a relative section by a complex bundle isomorphism preserves its integer. -/
theorem complexLineSectionWinding_naturality {P : TopPair.{0}} (s : P ⟶ thomPair ℂ E') :
    complexLineSectionWinding (s ≫ complexLineThomPairMap g φ hφ) =
      complexLineSectionWinding s := by
  rw [complexLineSectionWinding, TopPair.singularHomologyMap_comp, Category.assoc,
    complexLineThomWinding_naturality, complexLineSectionWinding]

end JainFirst
