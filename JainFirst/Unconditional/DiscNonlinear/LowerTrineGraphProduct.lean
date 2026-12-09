module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrinePhysicalBlock
public import JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Floer.Triangle
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.TrineHolomorphicDisc
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The local lower real chart of the actual dart sphere product. Its
rotations are fixed by the given ordered blocks at one vertex-constrained
physical centre. They do not depend on the nearby point being read. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

open Floer Floer.V4 Pairwise.TrineReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E : Type} [instV : Fintype V] [Fintype E] {G : Graph V E}
  (φ : ∀ i, Fin 3 ≃ G.Incident i)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Jₛ" => potentialProductStructure D
local notation "ι" => PSS.vertexDartEquiv G φ

def lowerOriginalDartTriple (i : V) (y : P) : TrineProduct :=
  toTuple (PSS.blockRestrict ι i y)

def lowerGraphRead (x : P) (hx : x ∈ G.vertexConstraint) (y : P) (i : V) : C3 :=
  lowerPhysicalBlockRead (carryToCanonical (originalLowerBlock φ x hx i))
    (lowerOriginalDartTriple φ i y)

def lowerGraphDomain (x : P) (hx : x ∈ G.vertexConstraint) (y : P) : Prop :=
  ∀ i, lowerPhysicalBlockDomain (carryToCanonical (originalLowerBlock φ x hx i))
    (lowerOriginalDartTriple φ i y)

omit instV in
/-- One actual constrained centre supplies every chart gate, and reads as
zero in the product coordinates, with no freely chosen alternate rotations. -/
theorem lowerGraphRead_at_centre [Fintype V] (x : P) (hx : x ∈ G.vertexConstraint) :
    lowerGraphDomain φ x hx x ∧ lowerGraphRead φ x hx x = 0 := by
  have hc (i : V) := lowerPhysicalBlockRead_at_centre (originalLowerBlock φ x hx i)
  constructor
  · intro i
    exact (hc i).1
  · funext i
    exact (hc i).2

omit instV in
/-- On the native chart, the real product locus is exactly the original graph vertex constraint. -/
theorem lowerGraphRead_real_iff [Fintype V] (x : P) (hx : x ∈ G.vertexConstraint) {y : P}
    (hy : lowerGraphDomain φ x hx y) :
    y ∈ G.vertexConstraint ↔ ∀ i, realAxes (lowerGraphRead φ x hx y i) := by
  rw [PSS.mem_vertexConstraint_iff G φ y]
  refine forall_congr' fun i ↦ ?_
  have h : lowerOriginalDartTriple φ i y ∈ Floer.triangle ↔
      PSS.blockRestrict ι i y ∈ trine :=
    toTuple_mem_nativeLabels false (PSS.blockRestrict ι i y)
  exact h.symm.trans (lowerPhysicalBlockRead_real_iff _ (hy i))

/-- The selected three coordinates of the product of projective lines.
The dart numbering is that of the original physical vertex. -/
private def lowerChooseRiemann (i : V) (z : D → OnePoint ℂ) : RiemannTrineProduct :=
  (z (ι ⟨i,0⟩), z (ι ⟨i,1⟩), z (ι ⟨i,2⟩))

omit instV in
private theorem chooseRiemann_holomorphic [Fintype V] (i : V) (z : D → OnePoint ℂ) :
    MDifferentiableAt 𝓘(ℂ,D → ℂ) 𝓘(ℂ,C3) (lowerChooseRiemann φ i) z := by
  change MDifferentiableAt 𝓘(ℂ,D → ℂ) 𝓘(ℂ,ℂ × (ℂ × ℂ)) _ z
  rw [← Floer.V4.pi_self_model ℂ ℂ D,modelWithCornersSelf_prod,
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact mdifferentiableAt_apply.prodMk (mdifferentiableAt_apply.prodMk mdifferentiableAt_apply)

private theorem lowerOriginalDartTriple_isPseudoholomorphicAt (i : V) (y : P) :
    IsPseudoholomorphicAt Jₛ Floer.triangleProductStructure (lowerOriginalDartTriple φ i) y := by
  let ℓ := lowerOriginalDartTriple φ i
  have hℓ : MDifferentiableAt Iₛ Floer.triangleModel ℓ y :=
    (contMDiff_toTuple.mdifferentiable (by simp) _).comp y
      ((PSS.contMDiff_blockRestrict ι i).mdifferentiable (by simp) _)
  have he : Floer.triangleCoordinates ∘ ℓ =
      (lowerChooseRiemann φ i) ∘ (potentialSphereCoordinates D) := by
    funext p
    simp only [Function.comp_apply,Floer.triangleCoordinates_apply,lowerChooseRiemann,
      potentialSphereCoordinates_apply]
    rfl
  have hP : IsPseudoholomorphicAt Jₛ
      (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ))
      (potentialSphereCoordinates D) y :=
    isPseudoholomorphicAt_iff_mfderiv.2
      ⟨(potentialSphereCoordinates D).mdifferentiable (by simp) _,
        SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  have hC : IsPseudoholomorphicAt Floer.triangleProductStructure
      (SmoothAlmostComplexStructure.ofComplexManifold C3 RiemannTrineProduct)
      Floer.triangleCoordinates (ℓ y) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨Floer.triangleCoordinates.mdifferentiable (by simp) _,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  have hCP := isPseudoholomorphicAt_ofComplexManifold_iff.mpr
    (chooseRiemann_holomorphic φ i (potentialSphereCoordinates D y))
  have hComp := hCP.comp hP
  rw [← he] at hComp
  exact hComp.of_comp hC (Floer.triangleCoordinates.isInvertible_mfderiv (by simp)).injective hℓ

/-- The full physical graph chart intertwines the actual round structure and
the standard product complex structure in its derivative at each chart point. -/
theorem lowerGraphRead_isPseudoholomorphicAt (x : P) (hx : x ∈ G.vertexConstraint) {y : P}
    (hy : lowerGraphDomain φ x hx y) :
    IsPseudoholomorphicAt Jₛ (SmoothAlmostComplexStructure.ofComplexManifold (V → C3) (V → C3))
      (lowerGraphRead φ x hx) y := by
  let F := lowerGraphRead φ x hx
  have hi (i : V) : IsPseudoholomorphicAt Jₛ (SmoothAlmostComplexStructure.ofComplexManifold C3 C3)
      (fun z : P ↦ F z i) y :=
    (lowerPhysicalBlockRead_isPseudoholomorphicAt _ (hy i)).comp
      (lowerOriginalDartTriple_isPseudoholomorphicAt φ i y)
  have hF : MDifferentiableAt Iₛ 𝓘(ℝ,V → C3) F y :=
    mdifferentiableAt_pi_space.2 fun i ↦ (hi i).mdifferentiableAt
  have hProj (i : V) (w : TangentSpace Iₛ y) :
      mfderiv Iₛ 𝓘(ℝ,C3) (fun z : P ↦ F z i) y w =
        mfderiv Iₛ 𝓘(ℝ,V → C3) F y w i := by
    have q := DFunLike.congr_fun (TauCeti.mvfderiv_apply hF i) w
    change mvfderiv Iₛ (fun z : P ↦ F z i) y w = mvfderiv Iₛ F y w i at q
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using q
  refine isPseudoholomorphicAt_iff_mfderiv.2 ⟨hF, fun w ↦ ?_⟩
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
  funext i
  have q := (hi i).mfderiv_apply_commute w
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, hProj, hProj] at q
  exact q

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_at_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_at_centre

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_real_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_real_iff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_isPseudoholomorphicAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_isPseudoholomorphicAt
