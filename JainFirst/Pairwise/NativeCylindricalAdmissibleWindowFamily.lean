module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindow
public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback

/-!
# Uniform confinement for every member of the actual admissible family

The original full-dart datum, height, edge, stage and test window are
retained by `ActualFamily`.  Its proved support restrictions discharge
the exterior analytic condition of native confinement.  Consequently the
same explicit rectangle confines all full ordinary strip carriers and all
moving-boundary solutions for each retained family member.  The bounds are
independent of the Hilbert parameter, the moving track and the strip.

This does not select regular parameters or construct independent endpoint
continuation/homotopy data.  Such data can use the separate native
continuation theorem once their exterior identities are proved.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer GraphTrace NativeFloerConfinement Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The exterior of the common confinement rectangle is contained in the
original frozen exterior, with strict inequalities at its boundary. -/
theorem commonWindow_compl_subset_exterior :
    (commonWindow W)ᶜ ⊆ NativeCylindricalDiagonal.exteriorRegion W := by
  intro z hz
  by_cases hre : |z.re| ≤ windowRadius W
  · have him : W.H < |z.im| := lt_of_not_ge (fun h ↦ hz ⟨hre, h⟩)
    rcases lt_abs.mp him with hp | hn
    · exact Or.inr (Or.inr (Or.inr (W.band_lt_H.trans hp)))
    · exact Or.inr (Or.inr (Or.inl (by linarith [W.band_lt_H])))
  · have hr := lt_of_not_ge hre
    rcases lt_abs.mp hr with hp | hn
    · exact Or.inr (Or.inl (by dsimp [windowRadius] at hp; linarith))
    · exact Or.inl (by dsimp [windowRadius] at hn; linarith)

namespace ActualFamily

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (s : Finset E) (a : Dart E → Vec3)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Rest" => (RD → UnitSphere)
local notation "π" =>
  cobordismFixedBoundary_planarProjection (N := Rest) (I := sphereProductModel RD)

variable {W edge hRef upper hUpper s a}
  (F : ActualFamily W edge hRef upper hUpper s a)

/-- The native projection equation is proved on the exact complement of
the preselected rectangle for every actual Hilbert-family member. -/
theorem window_exterior_J (b : HilbertParameters) (t : ℝ)
    (x : Target RD) (hx : x.1.1 ∉ commonWindow W)
    (v : TangentSpace (Model RD) x) :
    mvfderiv (Model RD) π x ((F.data b).complexStructure.tangentEndomorphism (t, x) v) =
      Complex.I * mvfderiv (Model RD) π x v :=
  exterior_J F b t x (commonWindow_compl_subset_exterior W hx) v

/-- Every full ordinary carrier of the actual family lies in one common
rectangle, for both stationary test graphs and every intervening graph. -/
theorem strip_mem_commonWindow (b : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {input output : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower (movingProfile W r) P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip (F.data b) input output) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W :=
  native_strip_mem_commonWindow W P' rest (F.data b)
    (hamiltonian_zero F b) (window_exterior_J F b) hr u

/-- Every original outgoing strip of every actual family member obeys
the same compact rectangle. -/
theorem outgoing_strip_mem_commonWindow (b : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    {input output : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip (F.data b) input output) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  have h : ∀ {i o : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower (movingProfile W 0) P')
      (cobordismFixedBoundaryUpper hR rest)} (v : Strip (F.data b) i o),
      ∀ p, (v.map p).1.1 ∈ commonWindow W :=
    fun v ↦ strip_mem_commonWindow F b P' rest (r := 0) (by norm_num) v
  rw [movingProfile_zero] at h
  exact h u

/-- The whole incoming carrier is confined, including cross-incoming
strips; the proof does not restrict to an individual diagonal block. -/
theorem incoming_strip_mem_commonWindow (b : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    {input output : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip (F.data b) input output) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  have h : ∀ {i o : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower (movingProfile W 1) P')
      (cobordismFixedBoundaryUpper hR rest)} (v : Strip (F.data b) i o),
      ∀ p, (v.map p).1.1 ∈ commonWindow W :=
    fun v ↦ strip_mem_commonWindow F b P' rest (r := 1) (by norm_num) v
  rw [movingProfile_one] at h
  exact h u

/-- The same original datum is retained throughout a moving-boundary
solution.  Its entire compactified image lies in the same rectangle,
uniformly over the actual Hilbert parameter and the complete moving track. -/
theorem moving_mem_commonWindow (b : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    (track : ChordInterval → ChordInterval)
    {input : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower (movingProfile W (track chordFinish)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    {output : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower (movingProfile W (track chordStart)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : ContinuationStrip (ContinuationData.ofStripData (F.data b))
      (fun r ↦ cobordismFixedBoundaryLower (movingProfile W (track r)) P')
      (fun _ ↦ cobordismFixedBoundaryUpper hR rest) input.val output.val) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W :=
  native_moving_mem_commonWindow W P' rest (F.data b)
    (hamiltonian_zero F b) (window_exterior_J F b) track u

end ActualFamily

end JainFirst.Pairwise.NativeCylindricalAdmissible
