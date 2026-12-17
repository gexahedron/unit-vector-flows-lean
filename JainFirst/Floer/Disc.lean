module

public import JainFirst.DiscMaslovOrientation
public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.RelativeLineWinding

/-!
# Holomorphic discs and their relative classes

A parametrized solution is smooth up to the unit circle and satisfies the
Cauchy–Riemann equation in the interior. The class uses the complex orientation.
Marked moduli are quotients of the class fibre by biholomorphisms of the disc.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- The interior of the complex unit disc. -/
abbrev openDisc : Set ℂ := ball 0 1

/-- The closed complex unit disc. -/
abbrev closedDisc : Set ℂ := closedBall 0 1

/-- The positively oriented unit circle, viewed as a subset of the complex plane. -/
abbrev discBoundary : Set ℂ := sphere 0 1

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth parametrized discs with boundary in the indicated subset. -/
structure Disc (L : Set M) where
  /-- The map in the complex plane, used on the closed unit disc. -/
  toFun : ℂ → M
  /-- Smoothness up to the boundary. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ toFun closedDisc
  /-- The Lagrangian boundary condition. -/
  boundary : MapsTo toFun discBoundary L

/-- Integral degree-two relative homology of an ambient space and a boundary subset. -/
abbrev DiscClass (L : Set M) :=
  ↥((TopPair.ofSubset (X := TopCat.of M) L).singularHomology (ModuleCat.of ℤ ℤ) 2)

variable {I} {L : Set M}

namespace Disc

instance : CoeFun (Disc I L) (fun _ ↦ ℂ → M) := ⟨toFun⟩

/-- The continuous map on the closed source. -/
def closedMap (u : Disc I L) : C(closedDisc, M) :=
  ⟨u ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp u.smooth.continuousOn⟩

/-- Evaluation at a boundary point takes values in the boundary condition. -/
def eval (u : Disc I L) (z : discBoundary) : L :=
  ⟨u z, u.boundary z.property⟩

/-- A disc is nonconstant when it takes distinct values on the closed source. -/
def Nonconstant (u : Disc I L) : Prop :=
  ∃ z w : closedDisc, u z ≠ u w

/-- The disc is simple if its immersed interior points with singleton preimage are dense
in the interior. This is the simplicity condition in Lazzarini's Theorem A. -/
def Simple (u : Disc I L) : Prop :=
  openDisc ⊆ closure {z ∈ openDisc |
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u z) ∧
      ∀ w ∈ closedDisc, u w = u z → w = z}

/-- The map of pairs in the real coordinate basis `1, I` of the complex plane. -/
def pairMap (u : Disc I L) : diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (X := TopCat.of M) L := by
  let f : C(TopCat.disk.{0} 2, M) :=
    ⟨fun z ↦ u (diskComplexParameter z),
      u.smooth.continuousOn.comp_continuous diskComplexParameter.continuous (by
        intro z
        rw [closedDisc, mem_closedBall_zero_iff, diskComplexParameter, ContinuousMap.coe_mk,
          LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
        exact z.down.property)⟩
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : g w ∈ L :=
    u.boundary (mem_sphere_zero_iff_norm.2 (norm_diskComplexParameter_boundary w))
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The integral relative homology class of the oriented disc. -/
def relClass (u : Disc I L) :
    DiscClass L :=
  TopPair.singularHomologyMap u.pairMap (ModuleCat.of ℤ ℤ) 2 complexOrientedDiskClass

/-- The relative Maslov index, read from a section of the squared determinant line. -/
def maslovIndex {F : M → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, TopologicalSpace (F x)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    (s : TopPair.ofSubset (X := TopCat.of M) L ⟶ thomPair ℂ F) (u : Disc I L) : ℤ :=
  complexLineSectionWinding s u.relClass

/-- Symplectic area with the complex orientation. For a holomorphic disc and compatible
target structure this is its energy. -/
def area (form : SmoothTwoForm I M) (u : Disc I L) : ℝ :=
  ∫ z in closedDisc, boundaryAreaDensity form u closedDisc z

/-- The holomorphic equation on the interior in real coordinates `1, I`. -/
def IsHolomorphic (u : Disc I L) (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ z ∈ openDisc, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
    J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))

end Disc

/-- Smooth pseudoholomorphic discs for a fixed boundary condition and target structure. -/
abbrev HolomorphicDisc (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (L : Set M) (J : SmoothAlmostComplexStructure I M) :=
  {u : Disc I L // u.IsHolomorphic J}

/-- A biholomorphic reparametrization with its inverse on the closed disc. Values outside
the source play no role. -/
structure DiscAutomorphism where
  /-- The forward change of parameter. -/
  toFun : ℂ → ℂ
  /-- The inverse change of parameter. -/
  invFun : ℂ → ℂ
  /-- The maps are inverse on the closed disc. -/
  inverse : Set.InvOn invFun toFun closedDisc closedDisc
  /-- Forward map on the interior. -/
  interior : MapsTo toFun openDisc openDisc
  /-- Inverse map on the interior. -/
  interior_inv : MapsTo invFun openDisc openDisc
  /-- Forward map on the boundary. -/
  boundary : MapsTo toFun discBoundary discBoundary
  /-- Inverse map on the boundary. -/
  boundary_inv : MapsTo invFun discBoundary discBoundary
  /-- Continuity on the closed disc. -/
  continuous : ContinuousOn toFun closedDisc
  /-- Continuity of the inverse on the closed disc. -/
  continuous_inv : ContinuousOn invFun closedDisc
  /-- Holomorphicity on the interior. -/
  holomorphic : DifferentiableOn ℂ toFun openDisc
  /-- Holomorphicity of the inverse on the interior. -/
  holomorphic_inv : DifferentiableOn ℂ invFun openDisc

namespace DiscAutomorphism

private theorem map_closed (f : ℂ → ℂ) (hi : MapsTo f openDisc openDisc)
    (hb : MapsTo f discBoundary discBoundary) : MapsTo f closedDisc closedDisc := by
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall.1 hz) with h | h
  · exact ball_subset_closedBall (hi h)
  · exact sphere_subset_closedBall (hb h)

/-- An automorphism sends the closed disc into itself. -/
theorem mapsTo_closed (f : DiscAutomorphism) : MapsTo f.toFun closedDisc closedDisc :=
  map_closed f.toFun f.interior f.boundary

/-- The inverse automorphism sends the closed disc into itself. -/
theorem mapsTo_closed_inv (f : DiscAutomorphism) : MapsTo f.invFun closedDisc closedDisc :=
  map_closed f.invFun f.interior_inv f.boundary_inv

/-- The identity reparametrization. -/
def refl : DiscAutomorphism where
  toFun := id
  invFun := id
  inverse := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  interior := mapsTo_id _
  interior_inv := mapsTo_id _
  boundary := mapsTo_id _
  boundary_inv := mapsTo_id _
  continuous := continuous_id.continuousOn
  continuous_inv := continuous_id.continuousOn
  holomorphic := differentiableOn_id
  holomorphic_inv := differentiableOn_id

/-- Reversal of a reparametrization. -/
def symm (f : DiscAutomorphism) : DiscAutomorphism where
  toFun := f.invFun
  invFun := f.toFun
  inverse := f.inverse.symm
  interior := f.interior_inv
  interior_inv := f.interior
  boundary := f.boundary_inv
  boundary_inv := f.boundary
  continuous := f.continuous_inv
  continuous_inv := f.continuous
  holomorphic := f.holomorphic_inv
  holomorphic_inv := f.holomorphic

/-- Composition of reparametrizations in path order. -/
def trans (f g : DiscAutomorphism) : DiscAutomorphism where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  inverse := ⟨fun _z hz ↦ (congrArg f.invFun (g.inverse.1 (f.mapsTo_closed hz))).trans
    (f.inverse.1 hz), fun _z hz ↦ (congrArg g.toFun (f.inverse.2 (g.mapsTo_closed_inv hz))).trans
    (g.inverse.2 hz)⟩
  interior := g.interior.comp f.interior
  interior_inv := f.interior_inv.comp g.interior_inv
  boundary := g.boundary.comp f.boundary
  boundary_inv := f.boundary_inv.comp g.boundary_inv
  continuous := g.continuous.comp f.continuous f.mapsTo_closed
  continuous_inv := f.continuous_inv.comp g.continuous_inv g.mapsTo_closed_inv
  holomorphic := g.holomorphic.comp f.holomorphic f.interior
  holomorphic_inv := f.holomorphic_inv.comp g.holomorphic_inv g.interior_inv

end DiscAutomorphism

variable {J : SmoothAlmostComplexStructure I M}

/-- The ordered distinct boundary markings on a disc in the indicated relative class. -/
structure MarkedDisc (J : SmoothAlmostComplexStructure I M) (k : ℕ)
    (B : DiscClass L) where
  /-- The solution and the Lagrangian boundary condition. -/
  map : HolomorphicDisc I L J
  /-- The relative class. -/
  class_eq : map.val.relClass = B
  /-- The ordered boundary marks. -/
  mark : Fin k ↪ discBoundary

namespace MarkedDisc

variable {k : ℕ} {B : DiscClass L}

/-- Joint reparametrization of a disc and its marks. -/
def Reparametrized (u v : MarkedDisc (L := L) J k B) : Prop :=
  ∃ f : DiscAutomorphism, EqOn u.map.val (v.map.val ∘ f.toFun) closedDisc ∧
    ∀ i, f.toFun (u.mark i) = v.mark i

/-- The setoid of biholomorphic reparametrizations. -/
def reparametrization (J : SmoothAlmostComplexStructure I M) (k : ℕ)
    (B : DiscClass L) :
    Setoid (MarkedDisc (L := L) J k B) where
  r := Reparametrized
  iseqv := by
    refine ⟨fun u ↦ ⟨DiscAutomorphism.refl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro u v ⟨f, h, hm⟩
      refine ⟨f.symm, ?_, fun i ↦ ?_⟩
      · intro z hz
        exact ((h (f.mapsTo_closed_inv hz)).trans (congrArg v.map.val (f.inverse.2 hz))).symm
      · change f.invFun (v.mark i) = u.mark i
        rw [← hm i]
        exact f.inverse.1 (sphere_subset_closedBall (u.mark i).property)
    · rintro u v w ⟨f, h, hm⟩ ⟨g, h', hm'⟩
      refine ⟨f.trans g, fun z hz ↦ (h hz).trans (h' (f.mapsTo_closed hz)), fun i ↦ ?_⟩
      change g.toFun (f.toFun (u.mark i)) = w.mark i
      rw [hm i, hm' i]

end MarkedDisc

/-- The marked moduli space for one relative class. -/
def DiscModuli (J : SmoothAlmostComplexStructure I M) (k : ℕ)
    (B : DiscClass L) :=
  Quotient (MarkedDisc.reparametrization (L := L) J k B)

/-- Boundary evaluation descends to the unparametrized moduli. -/
def DiscModuli.eval {k : ℕ} {B : DiscClass L}
    (i : Fin k) : DiscModuli (L := L) J k B → L :=
  Quotient.lift (fun u ↦ u.map.val.eval (u.mark i)) (by
    rintro u v ⟨f, h, hm⟩
    exact Subtype.ext ((h (sphere_subset_closedBall (u.mark i).property)).trans
      (congrArg v.map.val (hm i))))

end JainFirst.Floer
