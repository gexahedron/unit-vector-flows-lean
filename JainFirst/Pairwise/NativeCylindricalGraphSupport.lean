module

public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-!
# The original graph supports in the actual cylindrical end fibres

The remaining factors are read from the same original stage, with the selected
edge removed only from the coordinate index.  The constructed edge-first
diffeomorphism identifies the entire original torus, antidiagonal and outgoing
sphere supports with the three literal fibres of the completed trace.  In
particular, the torus identification requires the actual proper insertion
condition `edge ∉ s`.  No boundary-support equality is an input.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer GraphTrace NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [DecidableEq E] (edge : E)

/-- Every unselected original edge, with precisely its original stage condition. -/
def remainingStage (s : Finset E) : Set (RemainingDart edge → UnitSphere) :=
  {p | ∀ (f : E) (hf : f ≠ edge),
    if f ∈ s then
      (p ⟨(f, true), hf⟩ : Vec3) = -(p ⟨(f, false), hf⟩ : Vec3)
    else ∀ b : Bool, (p ⟨(f, b), hf⟩ : Vec3) 2 = 0}

/-- The literal support in the constructed compact coordinates. -/
def compactSupport (L : Set (Dart E → UnitSphere)) : Set (Compact edge) :=
  assemble edge ⁻¹' L

@[simp] theorem coordinates_mem_compactSupport (L : Set (Dart E → UnitSphere))
    (x : Dart E → UnitSphere) :
    coordinates edge x ∈ compactSupport edge L ↔ x ∈ L := by
  simp only [compactSupport, mem_preimage, assemble_coordinates]

theorem image_coordinates_support (L : Set (Dart E → UnitSphere)) :
    coordinates edge '' L = compactSupport edge L := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (coordinates_mem_compactSupport edge L x).mpr hx
  · intro hp
    exact ⟨assemble edge p, hp, coordinates_assemble edge p⟩

theorem image_assemble_support (L : Set (Dart E → UnitSphere)) :
    assemble edge '' compactSupport edge L = L := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    exact ⟨coordinates edge x, (coordinates_mem_compactSupport edge L x).mpr hx,
      assemble_coordinates edge x⟩

@[simp] theorem assemble_selected_false (p : Compact edge) :
    assemble edge p (edge, false) = p.1.1 := by
  simp [assemble]

@[simp] theorem assemble_selected_true (p : Compact edge) :
    assemble edge p (edge, true) = p.1.2 := by
  simp [assemble]

@[simp] theorem assemble_remaining (p : Compact edge) (f : E) (hf : f ≠ edge)
    (b : Bool) : assemble edge p (f, b) = p.2 ⟨(f, b), hf⟩ := by
  simp only [assemble, dite_eq_right hf]

/-- The unreplaced selected edge is exactly its two original equators. -/
theorem compactSupport_stage (s : Finset E) (he : edge ∉ s) :
    compactSupport edge (edgeStage s) =
      {p : UnitSphere × UnitSphere | (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0}
        ×ˢ remainingStage edge s := by
  ext p
  simp only [compactSupport, mem_preimage, edgeStage, mem_ofPred_eq, mem_prod]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hsel := h edge
      simp only [ite_eq_right he] at hsel
      exact ⟨by simpa using hsel false, by simpa using hsel true⟩
    · intro f hf
      simpa only [assemble_remaining edge p f hf] using h f
  · rintro ⟨hp, hr⟩ f
    by_cases hf : f = edge
    · subst f
      rw [ite_eq_right he]
      intro b
      cases b
      · simpa using hp.1
      · simpa using hp.2
    · simpa only [assemble_remaining edge p f hf] using hr f hf

/-- Replacing the selected edge gives the full antidiagonal, including both poles. -/
theorem compactSupport_stage_insert (s : Finset E) :
    compactSupport edge (edgeStage (insert edge s)) =
      {p : UnitSphere × UnitSphere | p.1 = -p.2} ×ˢ remainingStage edge s := by
  ext p
  simp only [compactSupport, mem_preimage, edgeStage, mem_ofPred_eq, mem_prod]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hsel := h edge
      simp only [Finset.mem_insert_self, ite_true, assemble_selected_true,
        assemble_selected_false] at hsel
      apply Subtype.ext
      change (p.1.1 : Vec3) = -(p.1.2 : Vec3)
      rw [hsel, neg_neg]
    · intro f hf
      simpa only [Finset.mem_insert, hf, false_or, assemble_remaining edge p f hf] using h f
  · rintro ⟨hp, hr⟩ f
    by_cases hf : f = edge
    · subst f
      simp only [Finset.mem_insert_self, ite_true, assemble_selected_true,
        assemble_selected_false]
      have hv := congrArg (fun q : UnitSphere ↦ (q : Vec3)) hp
      change (p.1.1 : Vec3) = -(p.1.2 : Vec3) at hv
      rw [hv, neg_neg]
    · simpa only [Finset.mem_insert, hf, false_or, assemble_remaining edge p f hf] using hr f hf

/-- The literal deformed outgoing sphere has the same untouched remaining stage. -/
theorem compactSupport_outgoing (R : ℝ) (s : Finset E) :
    compactSupport edge (nativeTraceOutgoingStage R s edge) =
      nativeSmoothedSurgerySphere R ×ˢ remainingStage edge s := by
  ext p
  simp only [compactSupport, mem_preimage, nativeTraceOutgoingStage, mem_ofPred_eq,
    assemble_selected_false, assemble_selected_true, mem_prod, remainingStage]
  constructor
  · rintro ⟨hp, hr⟩
    refine ⟨hp, ?_⟩
    intro f hf
    simpa only [assemble_remaining edge p f hf] using hr f hf
  · rintro ⟨hp, hr⟩
    refine ⟨hp, ?_⟩
    intro f hf
    simpa only [assemble_remaining edge p f hf] using hr f hf

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The actual outgoing compact support is the original full-dart outgoing support. -/
theorem outgoing_compactUpper (s : Finset E) :
    NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing) =
      compactSupport edge (nativeTraceOutgoingStage R s edge) := by
  rw [NativeCylindricalDiagonal.Fibre.compactUpper_outgoing, compactSupport_outgoing]

/-- The first incoming fibre is the original unreplaced graph stage. -/
theorem torus_compactUpper (s : Finset E) (he : edge ∉ s) :
    NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (cobordismFixedPlanarParam W.incomingProfile W.torusCrossing) =
      compactSupport edge (edgeStage s) := by
  rw [NativeCylindricalDiagonal.Fibre.compactUpper_torus, compactSupport_stage edge s he]

/-- The second incoming fibre is the same graph with precisely the selected edge replaced. -/
theorem antidiagonal_compactUpper (s : Finset E) :
    NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing) =
      compactSupport edge (edgeStage (insert edge s)) := by
  rw [NativeCylindricalDiagonal.Fibre.compactUpper_antidiagonal, compactSupport_stage_insert]

/-- The original enlarged-family brane, at each of the same three end indices. -/
def originalUpper (s : Finset E) (i : Fin 3) : Set (Dart E → UnitSphere) :=
  ![nativeTraceOutgoingStage R s edge, edgeStage s, edgeStage (insert edge s)] i

/-- All three actual fibre supports agree with the original graph supports. -/
theorem selected_compactUpper (s : Finset E) (he : edge ∉ s) (i : Fin 3) :
    NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (nativeCylindricalSelectedEndPoint W i) =
      compactSupport edge (originalUpper (R := R) edge s i) := by
  fin_cases i
  · exact outgoing_compactUpper edge W s
  · exact torus_compactUpper edge W s he
  · exact antidiagonal_compactUpper edge W s

variable [Fintype E]

/-- The supports above are those of the genuine existing compact Lagrangian branes. -/
theorem originalUpper_eq_brane_support (hsmall : R < 1 / 8) (s : Finset E) (i : Fin 3) :
    originalUpper (R := R) edge s i =
      (nativeTraceEndStageBrane hR hsmall edge (endIndex edge s i)).support := by
  fin_cases i
  · exact (nativeTraceEndStageBrane_outgoing_support hR hsmall edge s).symm
  · change edgeStage s = range (nativeStageParam s)
    exact (range_nativeStageParam s).symm
  · change edgeStage (insert edge s) = range (nativeStageParam (insert edge s))
    exact (range_nativeStageParam (insert edge s)).symm

end JainFirst.Pairwise.NativeCylindricalGraph
