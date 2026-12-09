module

public import JainFirst.Floer.V5_1.Regularity
public import JainFirst.Floer.V5_1.ClassInvariant
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Regularity

/-!
# Moving the artificial output-angle cut by explicit disc rotations

Every marked domain has a positive rotation which moves all its angles into the
interior of the ordered angle sector. Applying these rotations independently to
the components constructs an off-shell tree with identical physical paths and
lengths. Its component maps are reparametrizations of the original maps.

For actual solutions the remaining input is preservation of the native equations
by this explicit operation. Under exactly that hypothesis all native orbits have
interior representatives. Class preservation is the already proved V5.1 theorem,
and pure trajectories already lie in the interior sector. No orbit is discarded.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

/-- A positive rotation smaller than the remaining gap before the angle cut. -/
def interiorAngleShift {n : ℕ} (d : PolygonDomain n) : ℝ :=
  (2 * Real.pi - d.angle (Fin.last n)) / 2

/-- The specified rotation is strictly positive for every marked domain. -/
theorem interiorAngleShift_pos {n : ℕ} (d : PolygonDomain n) :
    0 < interiorAngleShift d := by
  unfold interiorAngleShift
  linarith [d.angle_lt (Fin.last n)]

/-- Shift every angle by a common positive amount without crossing the cut. -/
def interiorRotatedDomain {n : ℕ} (d : PolygonDomain n) : PolygonDomain n where
  angle i := d.angle i + interiorAngleShift d
  angle_nonneg i := add_nonneg (d.angle_nonneg i) (interiorAngleShift_pos d).le
  angle_lt i := by
    have hle := d.ordered.monotone (Fin.le_last i)
    dsimp [interiorAngleShift]
    linarith [d.angle_lt (Fin.last n)]
  ordered := by
    intro i j hij
    dsimp
    linarith [d.ordered hij]

/-- The output of the rotated domain lies strictly inside the angle sector. -/
theorem interiorRotatedDomain_output_pos {n : ℕ} (d : PolygonDomain n) :
    0 < (interiorRotatedDomain d).angle 0 := by
  simpa only [interiorRotatedDomain] using
    add_pos_of_nonneg_of_pos (d.angle_nonneg 0) (interiorAngleShift_pos d)

private theorem norm_rotation_factor {n : ℕ} (d : PolygonDomain n) :
    ‖Complex.exp ((interiorAngleShift d : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The actual conformal closed-disc rotation associated with the angle shift.
The automorphism construction is reused from the stable-extraction package. -/
def interiorDomainRotation {n : ℕ} (d : PolygonDomain n) : DiscAutomorphism :=
  StableExtraction.rotationDisc (Complex.exp ((interiorAngleShift d : ℂ) * Complex.I))
    (norm_rotation_factor d)

/-- The explicit rotation carries each labelled puncture to its new puncture. -/
theorem interiorDomainRotation_puncture {n : ℕ} (d : PolygonDomain n)
    (i : Fin (n + 1)) :
    (interiorDomainRotation d).toFun (d.puncture i) =
      (interiorRotatedDomain d).puncture i := by
  dsimp only [interiorDomainRotation, StableExtraction.rotationDisc, PolygonDomain.puncture,
    interiorRotatedDomain]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  exact mul_comm _ _

variable {V E : Type} [Fintype V] [Fintype E]

/-- Rotate every disc into the interior sector, keeping all flow data and lengths. -/
def interiorRotatedTree {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : TreedMap (V := V) (E := E) X where
  shape := u.shape
  domain v := interiorRotatedDomain (u.domain v)
  map v := (u.map v).comp
    ⟨fun w ↦ ⟨(interiorDomainRotation (u.domain v)).invFun w,
      (interiorDomainRotation (u.domain v)).mapsTo_closed_inv w.property⟩,
      ((interiorDomainRotation (u.domain v)).continuous_inv.domRestrict).subtype_mk _⟩
  path := u.path
  trajectory := u.trajectory
  length := u.length

omit [Fintype V] [Fintype E] in
/-- All components of the constructed off-shell tree avoid the artificial cut. -/
theorem interiorRotatedTree_output_pos {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label} (u : TreedMap (V := V) (E := E) X) :
    ∀ v, 0 < ((interiorRotatedTree u).domain v).angle 0 :=
  fun v ↦ interiorRotatedDomain_output_pos (u.domain v)

variable {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Whenever the explicitly rotated tree is a solution, it is geometrically
reparametrized from the original solution, with the same oriented flow paths. -/
theorem treeReparametrized_interiorRotatedTree {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z)
    (hrot : V5_1.IsTreedSolution D K φ F X x z (interiorRotatedTree u.val)) :
    V5_1.treeReparametrized D K φ F u ⟨interiorRotatedTree u.val, hrot⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a
    refine ⟨interiorDomainRotation (u.val.domain a), ?_, ?_⟩
    · intro i j hij
      have h : i = j := Fin.ext hij
      subst j
      exact interiorDomainRotation_puncture _ _
    · intro w
      change u.val.map a w = u.val.map a
        ⟨(interiorDomainRotation (u.val.domain a)).invFun
          ((interiorDomainRotation (u.val.domain a)).toFun w), _⟩
      congr 1
      exact Subtype.ext ((interiorDomainRotation (u.val.domain a)).inverse.1 w.property).symm
  · intro p _
    exact ⟨rfl, rfl⟩

/-- Exact representative coverage follows from preservation of the native equations
under the displayed rotations. This equation-preservation input remains open; class
preservation and the construction off the cut are conclusions, not hypotheses. -/
theorem hasInteriorRepresentatives_of_rotation_preserves_solutions
    (hrot : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z
      (u : V5_1.TreeConfiguration D K φ F X x z),
      V5_1.IsTreedSolution D K φ F X x z (interiorRotatedTree u.val)) :
    V5_1.HasInteriorRepresentatives D K φ F := by
  have hrep : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      ∃ v : V5_1.NativeConfiguration D K φ F (n + 1) X x z,
        V5_1.GoodRepresentative D K φ F v ∧
        V5_1.nativeReparametrized D K φ F (n + 1) X x z u v := by
    intro n X x z u
    cases n with
    | zero =>
      cases u with
      | inl u =>
        refine ⟨.inl ⟨interiorRotatedTree u.val, hrot 1 X x z u⟩,
          interiorRotatedTree_output_pos u.val, ?_⟩
        exact treeReparametrized_interiorRotatedTree D K φ F u (hrot 1 X x z u)
      | inr u =>
        exact ⟨.inr u, trivial, 0, fun s ↦ by simp⟩
    | succ n =>
      refine ⟨⟨interiorRotatedTree u.val, hrot _ X x z u⟩,
        interiorRotatedTree_output_pos u.val, ?_⟩
      exact treeReparametrized_interiorRotatedTree D K φ F u (hrot _ X x z u)
  intro n X x z q
  refine Quotient.inductionOn q ?_
  intro u
  obtain ⟨v, hgood, huv⟩ := hrep n X x z u
  refine ⟨v, hgood, ?_⟩
  apply Eq.symm
  apply Quotient.sound
  exact ⟨Relation.EqvGen.rel _ _ huv, V5_1.classInvariant D K φ F _ X x z u v huv⟩

end JainFirst.Floer.V5.Native
