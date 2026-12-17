module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleFamily
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-!
# Exact native readbacks for every admissible cylindrical parameter

All statements use the same constructed family on the same original full
target.  The Hamiltonian, full chord paths, lower time-boundary structure,
whole lower test graphs, and complete compact end equations are retained.
The planar projection is standard on the original exterior; no splitting
certificate is supplied by a caller.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Chords

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  {W : NativeCylindricalTestWindow hR} {base : StripData (form D)}

namespace Family

/-- Changing the compatible structure in this family preserves every
entire original Hamiltonian chord on any fixed original boundary sets. -/
def chordEquiv (F : Family D W base) (b : HilbertParameters)
    (L₀ L₁ : Set (Target D)) :
    HamiltonianChord (F.data b) L₀ L₁ ≃ HamiltonianChord base L₀ L₁ where
  toFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [F.sameHamiltonian b] using hv t ht⟩
  invFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [F.sameHamiltonian b] using hv t ht⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Subtype.ext rfl

@[simp] theorem chordEquiv_val (F : Family D W base) (b : HilbertParameters)
    (L₀ L₁ : Set (Target D)) (g : HamiltonianChord (F.data b) L₀ L₁) :
    (F.chordEquiv b L₀ L₁ g).val = g.val := rfl

theorem chords_finite (F : Family D W base) (b : HilbertParameters)
    (L₀ L₁ : Set (Target D)) [Finite (HamiltonianChord base L₀ L₁)] :
    Finite (HamiltonianChord (F.data b) L₀ L₁) :=
  Finite.of_equiv _ (F.chordEquiv b L₀ L₁).symm

end Family

end Chords

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

theorem selectedEndPoint_exterior (i : Fin 3) :
    nativeCylindricalSelectedEndPoint W i ∈ NativeCylindricalDiagonal.exteriorRegion W := by
  fin_cases i
  · exact NativeCylindricalDiagonal.outgoingGraph_exterior W rfl
  · exact NativeCylindricalDiagonal.incomingGraph_exterior W rfl
  · exact NativeCylindricalDiagonal.incomingGraph_exterior W rfl

/-- A genuine open neighbourhood of the whole selected end fibre. -/
def selectedEndNeighborhood (i : Fin 3) : Set ℂ :=
  NativeCylindricalDiagonal.exteriorRegion W ∩
    nativeCylindricalEndNeighborhood (R * horizontalTraceRotation.im) i

theorem selectedEndNeighborhood_isOpen (i : Fin 3) :
    IsOpen (selectedEndNeighborhood W i) :=
  (NativeCylindricalDiagonal.exteriorRegion_isOpen W).inter
    (isOpen_nativeCylindricalEndNeighborhood _ i)

theorem selectedEndPoint_mem_neighborhood (i : Fin 3) :
    nativeCylindricalSelectedEndPoint W i ∈ selectedEndNeighborhood W i :=
  ⟨selectedEndPoint_exterior W i, nativeCylindricalSelectedEndPoint_mem_neighborhood W i⟩

namespace ActualFamily

variable {W} {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge hRef upper hUpper s a)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "π" => cobordismFixedBoundary_planarProjection
  (N := (RD → UnitSphere)) (I := sphereProductModel RD)

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : IsManifold (sphereProductModel RD) ∞ (RD → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

/-- Every parameter has the literal original zero Hamiltonian. -/
theorem hamiltonian_zero (b : HilbertParameters) (t : ℝ) (x : Target RD) :
    (F.data b).hamiltonian (t, x) = 0 := by
  rw [F.sameHamiltonian b]
  rfl

/-- The actual exterior projection condition survives every parameter of
the single retained family. -/
theorem exterior_J (b : HilbertParameters) (t : ℝ) (x : Target RD)
    (hx : π x ∈ NativeCylindricalDiagonal.exteriorRegion W)
    (v : TangentSpace (Model RD) x) :
    mvfderiv (Model RD) π x ((F.data b).complexStructure.tangentEndomorphism (t, x) v) =
      Complex.I * mvfderiv (Model RD) π x v := by
  rw [F.exterior_readback b t x hx]
  exact NativeCylindricalActualEnds.shared_projection_J
    edge hRef upper hUpper s a _ t x v

/-- The Hamiltonian field itself vanishes, on the full actual target. -/
theorem hamiltonianVectorField_zero (b : HilbertParameters) (t : ℝ) (x : Target RD) :
    (form RD).hamiltonianVectorField
      (fun y ↦ (F.data b).hamiltonian (t, y)) x = 0 := by
  rw [show (fun y ↦ (F.data b).hamiltonian (t, y)) = fun _ ↦ (0 : ℝ) from
    funext (hamiltonian_zero F b t), SmoothTwoForm.hamiltonianVectorField_const]
  rfl

theorem projection_H (b : HilbertParameters) (t : ℝ) (x : Target RD) :
    mvfderiv (Model RD) π x ((form RD).hamiltonianVectorField
      (fun y ↦ (F.data b).hamiltonian (t, y)) x) = 0 := by
  rw [hamiltonianVectorField_zero F b t x, map_zero]

/-- Every full incoming chord path has an open frozen neighbourhood
disjoint from the closure of the actual perturbation support region. -/
theorem incoming_chord_protected (b : HilbertParameters)
    (P' : Set Compact) (rest : Set (RD → UnitSphere))
    (g : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    ((t : ℝ), g.val t) ∉ closure (freeRegion RD W) := by
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian (F.data b) (hamiltonian_zero F b) g t]
  apply not_mem_closure_freeRegion_of_exterior RD W
  apply NativeCylindricalDiagonal.incomingGraph_exterior W
  obtain ⟨y, hy⟩ := g.property.1.1
  rw [← hy]
  rfl

/-- The complete outgoing chord carrier has the same frozen-neighbourhood
property, for every Hilbert parameter. -/
theorem outgoing_chord_protected (b : HilbertParameters)
    (P' : Set Compact) (rest : Set (RD → UnitSphere))
    (g : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) (t : ChordInterval) :
    ((t : ℝ), g.val t) ∉ closure (freeRegion RD W) := by
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian (F.data b) (hamiltonian_zero F b) g t]
  apply not_mem_closure_freeRegion_of_exterior RD W
  apply NativeCylindricalDiagonal.outgoingGraph_exterior W
  obtain ⟨y, hy⟩ := g.property.1.1
  rw [← hy]
  rfl

/-- Every original compact end equation is retained on an open
neighbourhood of its complete planar fibre, at all real transverse times. -/
theorem at_end_neighborhood (b : HilbertParameters) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ selectedEndNeighborhood W i) (x : Compact)
    (v : TangentSpace (Model RD) ((z, x.1), x.2)) :
    (F.data b).complexStructure.tangentEndomorphism (t, ((z, x.1), x.2)) v =
      ((Complex.I * v.1.1,
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2)).1),
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2)).2) := by
  rw [F.exterior_readback b t ((z, x.1), x.2) hz.1]
  exact NativeCylindricalEdgeFirst.data_at_end RD
    (actualCompactLower_compatible edge hRef upper hUpper a)
    (actualCompactEnds edge hRef upper hUpper s a)
    (nativeCylindricalEndScale_pos hR) i t hz.2 x v

/-- Literal full end blocks, without replacing the originally retained
compact equations or any part of their chord paths. -/
theorem at_selected_end (b : HilbertParameters) (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace (Model RD) ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    (F.data b).complexStructure.tangentEndomorphism
      (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v =
      ((Complex.I * v.1.1,
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2)).1),
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2)).2) :=
  at_end_neighborhood F b i t (selectedEndPoint_mem_neighborhood W i) x v

/-- The vertical equation required by the actual full end-strip consumers. -/
theorem vertical_J (b : HilbertParameters) (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace Icompact x) :
    (F.data b).complexStructure.tangentEndomorphism
      (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) ((0, v.1), v.2) =
      ((0,
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) v).1),
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) v).2) := by
  simpa only [mul_zero, Prod.eta] using at_selected_end F b i t x ((0, v.1), v.2)

/-- In the original full-dart coordinates the retained end equation is
the originally prescribed one, through the actual coordinate derivative. -/
theorem at_original_end (b : HilbertParameters) (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace (Model RD) ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    let P := originalFinalData hRef upper hUpper a (endIndex edge s i)
    let p := ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)
    (F.data b).hamiltonian (t, p) =
        P.hamiltonian (t, NativeCylindricalReindex.assemble edge x) ∧
      ((F.data b).complexStructure.tangentEndomorphism (t, p) v).1.1 = Complex.I * v.1.1 ∧
      mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
        (((F.data b).complexStructure.tangentEndomorphism (t, p) v).1.2,
          ((F.data b).complexStructure.tangentEndomorphism (t, p) v).2) =
        P.complexStructure.tangentEndomorphism
          (t, NativeCylindricalReindex.assemble edge x)
          (mfderiv Icompact (sphereProductModel (Dart E))
            (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  simp only [F.sameHamiltonian b,
    F.exterior_readback b t ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)
      (selectedEndPoint_exterior W i)]
  exact actualSharedData_at_selected_end edge hRef upper hUpper W s a i t x v

/-- The same lower product structure is retained along every point of
every real member of the prescribed moving graph family. -/
theorem at_moving_lower (b : HilbertParameters) (r y : ℝ) (x : Compact)
    (v : TangentSpace (Model RD)
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) y, x.1), x.2)) :
    (F.data b).complexStructure.tangentEndomorphism
      (0, ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) y, x.1), x.2)) v =
      ((Complex.I * v.1.1,
        ((actualCompactLower edge hRef upper hUpper a).toEndomorphism x (v.1.2, v.2)).1),
        ((actualCompactLower edge hRef upper hUpper a).toEndomorphism x (v.1.2, v.2)).2) := by
  rw [F.boundary_readback b 0 _ (Or.inl rfl)]
  exact actualSharedData_at_moving_lower edge hRef upper hUpper W s a r y x v

/-- The complete moving lower family reads back to the same original
full-dart lower structure, not an independently normalized replacement. -/
theorem moving_lower_intertwines (b : HilbertParameters) (r y : ℝ) (x : Compact)
    (v : TangentSpace (Model RD)
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) y, x.1), x.2)) :
    let p := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) y, x.1), x.2)
    mfderiv Icompact (sphereProductModel (Dart E)) (NativeCylindricalReindex.assemble edge) x
      (((F.data b).complexStructure.tangentEndomorphism (0, p) v).1.2,
        ((F.data b).complexStructure.tangentEndomorphism (0, p) v).2) =
      (originalLower hRef upper hUpper a).toEndomorphism
        (NativeCylindricalReindex.assemble edge x)
        (mfderiv Icompact (sphereProductModel (Dart E))
          (NativeCylindricalReindex.assemble edge) x (v.1.2, v.2)) := by
  dsimp only
  simp only [F.boundary_readback b 0 _ (Or.inl rfl)]
  exact actualSharedData_moving_lower_intertwines edge hRef upper hUpper W s a r y x v

end ActualFamily

end JainFirst.Pairwise.NativeCylindricalAdmissible
