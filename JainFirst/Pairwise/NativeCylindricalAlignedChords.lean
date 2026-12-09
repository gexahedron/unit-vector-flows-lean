module

public import JainFirst.Pairwise.NativeCylindricalAlignedReadback
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-!
# Complete chord carriers for cylinders over aligned end paths

The Hamiltonian of every cylindrical member is zero. Its whole chord carrier
is therefore the same full paths as the seed carrier, with the same boundary
labels. The lower label is independent of the chosen aligned end paths because
all of their height equations have the same Hamiltonian flow. Finiteness of
the retained seed carriers consequently gives finiteness for every member.

No regularity, finite strip carrier, end gap or new height selection is used.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAlignedChords

open Floer Floer.V4 GraphTrace NativeCylindricalReindex
  NativeCylindricalAlignedAdmissible CylindricalGraphBraneAttachment
open NativeCylindricalOriginalEnds (AlignedEndReferences)

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "RD" => RemainingDart edge
local notation "Ambient" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm RD

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance : IsManifold (sphereProductModel RD) ∞ (RD → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

/-- Equal Hamiltonians identify the entire native carriers by the identity
on paths, independently of the complex structures. -/
def chordEquivOfHamiltonian {A₀ A₁ : StripData σ}
    (hH : (A₀).hamiltonian = A₁.hamiltonian) (L₀ L₁ : Set Ambient) :
    HamiltonianChord A₀ L₀ L₁ ≃ HamiltonianChord A₁ L₀ L₁ where
  toFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [hH] using hv t ht⟩
  invFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [hH] using hv t ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem chordEquivOfHamiltonian_val {A₀ A₁ : StripData σ}
    (hH : (A₀).hamiltonian = A₁.hamiltonian) (L₀ L₁ : Set Ambient)
    (g : HamiltonianChord A₀ L₀ L₁) :
    (chordEquivOfHamiltonian hH L₀ L₁ g).val = g.val := rfl

variable {B : AlignedEndReferences E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge B s a) (b : JainFirst.Analysis.HilbertParameters)

local notation "A₀" => NativeCylindricalOriginalEnds.actualSharedData edge hRef upper hUpper
  s a (R * horizontalTraceRotation.im)

/-- A member of any aligned family and the retained Cayley seed have the
same zero Hamiltonian at the same original height and stage. -/
theorem seed_hamiltonian_eq : (A₀).hamiltonian = (F.data b).hamiltonian := by
  apply DFunLike.ext
  rintro ⟨t, x⟩
  rw [NativeCylindricalOriginalEnds.actualSharedData_hamiltonian,
    ActualFamily.hamiltonian_zero F b]

/-- The seed and the member have exactly the same complete chord paths. -/
def seedChordEquiv (L₀ L₁ : Set Ambient) :
    HamiltonianChord A₀ L₀ L₁ ≃ HamiltonianChord (F.data b) L₀ L₁ :=
  chordEquivOfHamiltonian (seed_hamiltonian_eq hRef upper hUpper F b) L₀ L₁

@[simp] theorem seedChordEquiv_val (L₀ L₁ : Set Ambient)
    (g : HamiltonianChord A₀ L₀ L₁) :
    (seedChordEquiv hRef upper hUpper F b L₀ L₁ g).val = g.val := rfl

/-- Finiteness transfers for the entire same-label carrier. -/
theorem seed_chords_finite_iff (L₀ L₁ : Set Ambient) :
    Finite (HamiltonianChord A₀ L₀ L₁) ↔
      Finite (HamiltonianChord (F.data b) L₀ L₁) :=
  (seedChordEquiv hRef upper hUpper F b L₀ L₁).finite_iff

section GraphLabels

variable {V : Type} [Fintype V] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [DecidableEq E] [Fintype V] in
/-- The moved vertex support depends only on the common height flow, not
on the aligned reference path or on the end index. -/
theorem height_lower_support_eq_seed (B : AlignedEndReferences E)
    (a : Dart E → Vec3) (i j : Finset E × Bool) :
    chordFinalLower (NativeCylindricalAligned.originalHeightData B a i) G.vertexConstraint =
      chordFinalLower (NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a j)
        G.vertexConstraint := by
  unfold chordFinalLower
  have hflow : chordFlow (NativeCylindricalAligned.originalHeightData B a i) 0 1 =
      chordFlow (NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a j) 0 1 := by
    funext x
    exact nativeTraceEnds_heightFlow_reference_eq (B.reference i)
      (NativeCylindricalOriginalEnds.originalReference hRef upper hUpper j) a 0 1 x
  rw [hflow]

/-- The actual analytic lower brane retains precisely the seed support. -/
theorem lowerBrane_support_eq_seed (B : AlignedEndReferences E)
    (a : Dart E → Vec3) (i j : Finset E × Bool)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) :
    (lowerBrane G φ edge (NativeCylindricalAligned.originalHeightData B a i) hprofile).support =
      (lowerBrane G φ edge
        (NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a j) hprofile).support := by
  rw [lowerBrane_support, lowerBrane_support,
    height_lower_support_eq_seed hRef upper hUpper G B a i j]

variable [Fact (R < 1 / 8)]
  (hFinite : ∀ i : Finset E × Bool,
    Finite (HamiltonianChord
      (NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a i)
      G.vertexConstraint (range (nativeTraceEndStageParam hR
        (Fact.out (p := R < 1 / 8)) edge i))))

include hFinite

/-- Every member of every aligned cylinder has a finite full outgoing
carrier, at the same height and the literal constructed graph branes. -/
theorem outgoingChords_finite :
    Finite (HamiltonianChord (F.data b)
      (lowerBrane G φ edge (NativeCylindricalAligned.originalHeightData B a (∅, false))
        (show ContDiff ℝ ∞ W.outgoingProfile from
          contDiff_cylindricalTestProfile W.H (W.C + 1))).support
      (upperBrane edge hR s).support) := by
  rw [lowerBrane_support_eq_seed hRef upper hUpper G φ B a (∅, false) (∅, false)]
  apply (seed_chords_finite_iff hRef upper hUpper F b _ _).mp
  exact CylindricalGraphBraneAttachment.outgoingChords_finite
    G φ edge hRef upper hUpper W a hFinite s

/-- At every proper stage the full incoming carrier is finite as well;
both original crossing fibres are included. -/
theorem incomingChords_finite (he : edge ∉ s) :
    Finite (HamiltonianChord (F.data b)
      (lowerBrane G φ edge (NativeCylindricalAligned.originalHeightData B a (∅, false))
        (show ContDiff ℝ ∞ W.incomingProfile from
          contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      (upperBrane edge hR s).support) := by
  rw [lowerBrane_support_eq_seed hRef upper hUpper G φ B a (∅, false) (∅, false)]
  apply (seed_chords_finite_iff hRef upper hUpper F b _ _).mp
  exact CylindricalGraphBraneAttachment.incomingChords_finite
    G φ edge hRef upper hUpper W a hFinite s he

end GraphLabels

end JainFirst.Pairwise.NativeCylindricalAlignedChords
