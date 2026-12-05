module

public import JainFirst.Pairwise.NativeCylindricalDiagonalGeometry
public import JainFirst.Pairwise.NativeFloerConfinement
public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData

/-!
# The actual free region of the cylindrical comparison

The perturbations are supported at interior transverse times over the
interior of the original central trace rectangle.  This region has compact
closure on the full planar-times-sphere target.  Its complement contains
both complete test graphs and every original selected end fibre.
-/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Target (D : Type) := CobordismFixedBoundaryAmbient (D → UnitSphere)

abbrev Model (D : Type) [Fintype D] :=
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

abbrev Ambient (D : Type) := ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

variable (D : Type)
variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The whole permitted interior time-target region, selected before any
strip, parameter or regularity witness. -/
def freeRegion : Set (ℝ × Target D) :=
  {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ |q.2.1.1.re| < W.C ∧ |q.2.1.1.im| < W.B}

/-- The permitted region is nonempty independently of any solution. -/
theorem freeRegion_nonempty : (freeRegion D W).Nonempty := by
  obtain ⟨p⟩ := (inferInstance : Nonempty UnitSphere)
  refine ⟨((1 / 2 : ℝ), ((0, (p, p)), fun _ : D ↦ p)), ?_⟩
  simp only [freeRegion, mem_ofPred_eq, Complex.zero_re, Complex.zero_im, abs_zero]
  exact ⟨⟨by norm_num, by norm_num⟩, W.Cpos, W.Bpos⟩

theorem freeRegion_isOpen : IsOpen (freeRegion D W) := by
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_snd.fst.fst).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_snd.fst.fst).abs continuous_const))

/-- The planar rectangle and every original sphere factor are retained.
Compactness is proved for the entire free region, not for a supplied
compact set of solutions. -/
theorem freeRegion_closure_isCompact : IsCompact (closure (freeRegion D W)) := by
  let K : Set (ℝ × Target D) :=
    Icc (0 : ℝ) 1 ×ˢ
      ((NativeFloerConfinement.window W.C W.B ×ˢ
        (univ : Set (UnitSphere × UnitSphere))) ×ˢ (univ : Set (D → UnitSphere)))
  have hK : IsCompact K := isCompact_Icc.prod
    (((NativeFloerConfinement.isCompact_window W.C W.B).prod isCompact_univ).prod
      isCompact_univ)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro q hq
  exact ⟨⟨hq.1.1.le, hq.1.2.le⟩,
    ⟨⟨⟨hq.2.1.le, hq.2.2.le⟩, mem_univ _⟩, mem_univ _⟩⟩

theorem closure_freeRegion_bounds {q : ℝ × Target D}
    (hq : q ∈ closure (freeRegion D W)) :
    q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2.1.1.re| ≤ W.C ∧ |q.2.1.1.im| ≤ W.B := by
  have hc : IsClosed {p : ℝ × Target D |
      p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.2.1.1.re| ≤ W.C ∧ |p.2.1.1.im| ≤ W.B} :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (Complex.continuous_re.comp continuous_snd.fst.fst).abs continuous_const).inter
        (isClosed_le (Complex.continuous_im.comp continuous_snd.fst.fst).abs continuous_const))
  have hsub : freeRegion D W ⊆ {p : ℝ × Target D |
      p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.2.1.1.re| ≤ W.C ∧ |p.2.1.1.im| ≤ W.B} :=
    fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
  exact closure_minimal hsub hc hq

/-- The actual end and lower-graph exterior is disjoint even from the
closure of the perturbation region, giving true frozen neighbourhoods. -/
theorem not_mem_closure_freeRegion_of_exterior (t : ℝ) (x : Target D)
    (hx : x.1.1 ∈ NativeCylindricalDiagonal.exteriorRegion W) :
    (t, x) ∉ closure (freeRegion D W) := by
  intro h
  have hb := closure_freeRegion_bounds D W h
  have hre := abs_le.mp hb.2.1
  have him := abs_le.mp hb.2.2
  rcases hx with hx | hx | hx | hx <;> linarith

theorem not_mem_freeRegion_of_boundary_time (t : ℝ) (x : Target D)
    (ht : t = 0 ∨ t = 1) : (t, x) ∉ freeRegion D W := by
  intro h
  rcases ht with rfl | rfl
  · exact lt_irrefl (0 : ℝ) h.1.1
  · exact lt_irrefl (1 : ℝ) h.1.2

/-- Every target point over the original exterior is frozen at every time. -/
theorem not_mem_freeRegion_of_exterior (t : ℝ) (x : Target D)
    (hx : x.1.1 ∈ NativeCylindricalDiagonal.exteriorRegion W) :
    (t, x) ∉ freeRegion D W := by
  intro h
  have hre := abs_lt.mp h.2.1
  have him := abs_lt.mp h.2.2
  rcases hx with hx | hx | hx | hx <;> linarith

theorem incoming_graph_not_mem_freeRegion (t : ℝ) (x : Target D)
    (hx : x.1.1.im = W.incomingProfile x.1.1.re) :
    (t, x) ∉ freeRegion D W :=
  not_mem_freeRegion_of_exterior D W t x
    (NativeCylindricalDiagonal.incomingGraph_exterior W hx)

theorem outgoing_graph_not_mem_freeRegion (t : ℝ) (x : Target D)
    (hx : x.1.1.im = W.outgoingProfile x.1.1.re) :
    (t, x) ∉ freeRegion D W :=
  not_mem_freeRegion_of_exterior D W t x
    (NativeCylindricalDiagonal.outgoingGraph_exterior W hx)

/-- An open half-plane containing each incoming crossing is unchanged;
this retains complete end neighbourhoods rather than a single point. -/
theorem not_mem_freeRegion_of_left (t : ℝ) (x : Target D)
    (hx : x.1.1.re < -W.C) : (t, x) ∉ freeRegion D W :=
  not_mem_freeRegion_of_exterior D W t x (Or.inl hx)

/-- The whole open right end half-plane is unchanged. -/
theorem not_mem_freeRegion_of_right (t : ℝ) (x : Target D)
    (hx : W.C < x.1.1.re) : (t, x) ∉ freeRegion D W :=
  not_mem_freeRegion_of_exterior D W t x (Or.inr (Or.inl hx))

end JainFirst.Pairwise.NativeCylindricalAdmissible
