module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.NativeCylindricalAlignedEndCounts
public import JainFirst.Pairwise.NativeCylindricalGraphEndClasses
public import JainFirst.Pairwise.NativeCylindricalGraphEndCounts
public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
public import JainFirst.Unconditional.CylindricalRegularity.Cross.Classification
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass

/-!
# Full-dart diagonal strip carriers for the retained cylindrical members

Extends the full-dart graph-end carrier homeomorphisms (`NativeCylindricalGraphEnds`,
`NativeCylindricalGraphIncoming`, `NativeCylindricalGraphEndClasses`) from the Cayley
seed baseline to **every** member `retainedData hQ W p s b` of the retained
two-parameter aligned families `retainedFamily hQ W p s`, and composes them with the
Hamiltonian final-frame homeomorphisms back to the literal isolated-end data
`Q.data p (endIndex edge s k)`:

* `k = 0` (outgoing, every stage `s : Finset E`): `(insert edge s, true)`
* `k = 1` (incoming torus, every proper stage `edge ∉ s`): `(s, false)`
* `k = 2` (incoming antidiagonal, every proper stage `edge ∉ s`): `(insert edge s, false)`

Also constructs the disjoint-sum decomposition of the complete incoming chord carrier
`EndChord(insert edge s, false) ⊕ EndChord(s, false) ≃ InChord`, proves the forbidden
cross-incoming direction (`antidiagonal → torus`) has `IsEmpty (Strip ...)`, and proves
exact `PolygonClass` naturality along the literal full-dart fibre inclusions.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Cross

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

local instance endBlocksCarriersVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩

local instance endBlocksCarriersSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local instance endBlocksCarriersProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-! ## Elementary equality-transport homeomorphisms (preserving physical maps & classes) -/

section TransportHelpers

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

def chordTransport {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') :
    HamiltonianChord P₁ L₀ L₁ ≃ HamiltonianChord P₂ L₀' L₁' where
  -- Keep the path literal. Only its endpoint and equation proofs need transport.
  toFun x := ⟨x.val, by subst hP h₀ h₁; exact x.property⟩
  invFun x := ⟨x.val, by subst hP h₀ h₁; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem chordTransport_val {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') (x : HamiltonianChord P₁ L₀ L₁) :
    (chordTransport hP h₀ h₁ x).val = x.val := rfl

/-- Change the data and boundary labels without changing the continuous map. -/
def relabelStrip {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} (u : Strip P₁ x y) :
    Strip P₂ (chordTransport hP h₀ h₁ x) (chordTransport hP h₀ h₁ y) where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := by subst h₀; exact u.atLower
  atUpper := by subst h₁; exact u.atUpper
  smooth := u.smooth
  equation := by subst hP; exact u.equation
  finiteEnergy := by subst hP; exact u.finiteEnergy

def stripTransport {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} :
    Strip P₁ x y ≃ₜ Strip P₂ (chordTransport hP h₀ h₁ x) (chordTransport hP h₀ h₁ y) where
  toFun := relabelStrip hP h₀ h₁
  invFun v := relabelStrip hP.symm h₀.symm h₁.symm v
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by subst hP h₀ h₁; exact continuous_id
  continuous_invFun := by subst hP h₀ h₁; exact continuous_id

@[simp] theorem stripTransport_map {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} (u : Strip P₁ x y) :
    (stripTransport hP h₀ h₁ u).map = u.map := rfl

def moduliTransport {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} :
    StripModuli x y ≃ₜ StripModuli (chordTransport hP h₀ h₁ x) (chordTransport hP h₀ h₁ y) := by
  subst h₁ h₀ hP
  exact Homeomorph.refl _

@[simp] theorem moduliTransport_mk {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} (u : Strip P₁ x y) (hu : u.Nonstationary) :
    moduliTransport hP h₀ h₁ (Quotient.mk _ ⟨u, hu⟩) =
      Quotient.mk _ ⟨stripTransport hP h₀ h₁ u, by subst hP h₀ h₁; exact hu⟩ := by
  subst hP h₀ h₁
  rfl

def isolatedTransport {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} :
    IsolatedStrip x y ≃ₜ IsolatedStrip (chordTransport hP h₀ h₁ x) (chordTransport hP h₀ h₁ y) := by
  subst h₁ h₀ hP
  exact Homeomorph.refl _

@[simp] theorem isolatedTransport_val {P₁ P₂ : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    (hP : P₁ = P₂) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord P₁ L₀ L₁} (q : IsolatedStrip x y) :
    (isolatedTransport hP h₀ h₁ q).val = moduliTransport hP h₀ h₁ q.val := by
  subst hP h₀ h₁
  rfl

def stripEndpointTransport {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y') :
    Strip P x y ≃ₜ Strip P x' y' := by
  subst hx hy
  exact Homeomorph.refl _

@[simp] theorem stripEndpointTransport_map {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y') (u : Strip P x y) :
    (stripEndpointTransport hx hy u).map = u.map := by
  subst hx hy
  rfl

def moduliEndpointTransport {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y') :
    StripModuli x y ≃ₜ StripModuli x' y' := by
  subst hx hy
  exact Homeomorph.refl _

@[simp] theorem moduliEndpointTransport_mk {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y')
    (u : Strip P x y) (hu : u.Nonstationary) :
    moduliEndpointTransport hx hy (Quotient.mk _ ⟨u, hu⟩) =
      Quotient.mk _ ⟨stripEndpointTransport hx hy u, by subst hx hy; exact hu⟩ := by
  subst hx hy
  rfl

def isolatedEndpointTransport {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y') :
    IsolatedStrip x y ≃ₜ IsolatedStrip x' y' := by
  subst hx hy
  exact Homeomorph.refl _

@[simp] theorem isolatedEndpointTransport_val {P : StripData form} {L₀ L₁ : Set M}
    {x x' y y' : HamiltonianChord P L₀ L₁} (hx : x = x') (hy : y = y')
    (q : IsolatedStrip x y) :
    (isolatedEndpointTransport hx hy q).val = moduliEndpointTransport hx hy q.val := by
  subst hx hy
  rfl

private theorem signedClass_congr_map {X : Type} [TopologicalSpace X]
    (L : Bool → Set X) (F H : C(ChordInterval × ChordInterval, X))
    (hF₀ : ∀ s, F (s, chordStart) ∈ L false)
    (hF₁ : ∀ s, F (s, chordFinish) ∈ L true)
    (hH₀ : ∀ s, H (s, chordStart) ∈ L false)
    (hH₁ : ∀ s, H (s, chordFinish) ∈ L true) (h : F = H) :
    signedSquareClass L false true F hF₀ hF₁ =
      signedSquareClass L false true H hH₀ hH₁ := by
  cases h
  rfl

end TransportHelpers

/-! ## Retained-member full-dart carriers -/

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hωF" => sphereProductForm_isSymplectic (Dart E)
local notation "RD" => RemainingDart edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "Moved" => originalMovedLower G hRef upper hUpper a
local notation "C₀" => compactSupport edge Moved
local notation "Rest" s:max => remainingStage edge s
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (Rest s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i

include hQ in
/-- Every end-family member `Q.data p i` has the exact same time-one Hamiltonian
homeomorphism as the retained seed height datum `P₀`. -/
theorem member_timeOneHomeomorph_eq (p : HilbertParameters) (i : Finset E × Bool) :
    chordTimeOneHomeomorph (Q.data p i) hωF = chordTimeOneHomeomorph P₀ hωF := by
  apply Homeomorph.ext
  intro x
  change chordFlow (Q.data p i) 0 1 x = chordFlow P₀ 0 1 x
  rw [← memberHeight_eq hQ p i]
  exact nativeTraceEnds_heightFlow_reference_eq
    ((references hQ p).reference i)
    (NativeCylindricalOriginalEnds.originalReference hRef upper hUpper (∅, false))
    a 0 1 x

include hQ in
/-- Every end-family member's final-frame moved lower support equals the single common
moved vertex support `originalMovedLower G hRef upper hUpper a`. -/
theorem member_chordFinalLower_eq (p : HilbertParameters) (i : Finset E × Bool) :
    chordFinalLower (Q.data p i) G.vertexConstraint = Moved := by
  rw [← memberHeight_eq hQ p i]
  exact height_lower_support_eq_seed hRef upper hUpper G (references hQ p) a i (∅, false)

/-- The `memberFinalData` datum has zero Hamiltonian everywhere. -/
theorem memberFinalData_hamiltonian (p : HilbertParameters) (i : Finset E × Bool)
    (t : ℝ) (x : Dart E → UnitSphere) :
    (memberFinalData (Q := Q) p i).hamiltonian (t, x) = 0 :=
  rfl

/-- All three `nativeTraceEndUpperSupport` sets match `originalUpper edge s k`. -/
theorem endUpperSupport_eq_originalUpper (s : Finset E) (k : Fin 3) :
    EndSup (endIndex edge s k) = originalUpper (R := R) edge s k := by
  fin_cases k
  · exact nativeTraceEndUpperSupport_outgoing hR (Fact.out (p := R < 1 / 8)) edge s
  · rfl
  · rfl

include hQ in
/-- The full-dart chord space of `Q.data p i` is finite for every `p` and `i`. -/
theorem member_endChords_finite (p : HilbertParameters) (i : Finset E × Bool) :
    Finite (HamiltonianChord (Q.data p i) G.vertexConstraint (EndSup i)) := by
  rw [nativeTraceEndUpperSupport_eq_range]
  exact (hQ p i).2.2.2.2.2.2.1

/-- `NativeCylindricalAlignedEnds.incomingParameter` and `NativeCylindricalActualEnds.incomingParameter`
agree definitionally. -/
theorem incomingParameter_eq (i : Fin 2) :
    NativeCylindricalAlignedEnds.incomingParameter WB i =
      NativeCylindricalActualEnds.incomingParameter WB i := rfl

/-! ### Outgoing diagonal carrier (`k = 0`, every stage `s : Finset E`) -/

section Outgoing

variable (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)

/-- Final-frame outgoing full-dart chord to actual cylindrical outgoing chord. -/
def outgoingFinalChordEquiv :
    HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
        (originalUpper (R := R) edge s 0) ≃
      HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s) :=
  (NativeCylindricalGraph.chordEquiv edge
      (memberFinalData (Q := Q) p (endIndex edge s 0))
      (memberFinalData_hamiltonian p (endIndex edge s 0))
      Moved (originalUpper (R := R) edge s 0)).symm.trans
    ((chordTransport (memberCompactEnds_eq hQ p s 0).symm rfl
        (outgoing_compactUpper edge WB s).symm).trans
      (NativeCylindricalAlignedEnds.outgoingChordEquiv (retainedFamily hQ W p s) b C₀ (Rest s)))

/-- Final-frame chord equivalence whose forward function is definitionally `chordFinalFrameChord`. -/
def finalFrameChordEquiv (P : StripData (sphereProductForm (Dart E)))
    (S₀ S₁ : Set (Dart E → UnitSphere)) :
    HamiltonianChord P S₀ S₁ ≃
      HamiltonianChord (chordFinalFrameData P hωF) (chordFinalLower P S₀) S₁ where
  toFun := chordFinalFrameChord P hωF
  invFun := (chordFinalFrameChordEquiv P hωF).symm
  left_inv x := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv P hωF).symm_apply_apply x
  right_inv y := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv P hωF).apply_symm_apply y

/-- Original height-Hamiltonian outgoing full-dart chord to actual cylindrical outgoing chord. -/
def outgoingFullChordEquiv :
    HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
        (EndSup (endIndex edge s 0)) ≃
      HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s) :=
  (finalFrameChordEquiv (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))).trans
    ((chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)).trans
      (outgoingFinalChordEquiv hQ W p s b))

/-- Final-frame outgoing strip space homeomorphism (`memberFinalData ↔ retainedData`). -/
def outgoingFinalStripHomeomorph
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)} :
    Strip (memberFinalData (Q := Q) p (endIndex edge s 0)) x y ≃ₜ
      Strip (retainedData hQ W p s b)
        (outgoingFinalChordEquiv hQ W p s b x) (outgoingFinalChordEquiv hQ W p s b y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s 0)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) y
  (stripEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.stripHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s 0) (input := cx) (output := cy)).symm.trans
      ((stripTransport (memberCompactEnds_eq hQ p s 0).symm rfl
          (outgoing_compactUpper edge WB s).symm).trans
        (NativeCylindricalAlignedEnds.outgoingStripHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s))))

/-- The outgoing final-frame homeomorphism inserts the literal physical map along
`fullEndInclusion`. -/
theorem outgoingFinalStripHomeomorph_map
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)}
    (u : Strip (memberFinalData (Q := Q) p (endIndex edge s 0)) x y) :
    (outgoingFinalStripHomeomorph hQ W p s b u).map =
      (fullEndInclusion edge (WB).outgoingProfile (WB).outgoingCrossing).hom.comp u.map := by
  ext z : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion
      (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
      ((stripTransport (memberCompactEnds_eq hQ p s 0).symm rfl
          (outgoing_compactUpper edge WB s).symm
        (compactStrip edge _ (memberFinalData_hamiltonian p (endIndex edge s 0)) _ _
          (stripEndpointTransport _ _ u))).map z) = _
  rw [stripTransport_map]
  change NativeCylindricalDiagonal.Fibre.compactInsertion _
      (coordinates edge ((stripEndpointTransport _ _ u).map z)) = _
  rw [stripEndpointTransport_map]
  rfl

/-- Exact signed integral class naturality for outgoing final-frame strips. -/
theorem outgoingFinalStripHomeomorph_polygonClass
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)}
    (u : Strip (memberFinalData (Q := Q) p (endIndex edge s 0)) x y) :
    (outgoingFinalStripHomeomorph hQ W p s b u).polygonClass =
      outgoingEndClassMap edge WB s Moved u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  exact (signedClass_congr_map _ _ _ _ _ _ _
      (outgoingFinalStripHomeomorph_map hQ W p s b u)).trans
    (signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
      (fullEndInclusion edge (WB).outgoingProfile (WB).outgoingCrossing) id
      (fullEndInclusion_labels edge hR (WB).outgoingProfile (WB).outgoingCrossing
        Moved (originalUpper (R := R) edge s 0) (Rest s)
        (outgoing_compactUpper edge WB s))).symm

/-- Final-frame outgoing translation-quotient homeomorphism. -/
def outgoingFinalModuliHomeomorph
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)} :
    StripModuli x y ≃ₜ
      StripModuli (outgoingFinalChordEquiv hQ W p s b x)
        (outgoingFinalChordEquiv hQ W p s b y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s 0)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) y
  (moduliEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.moduliHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s 0) (x := cx) (y := cy)).symm.trans
      ((moduliTransport (memberCompactEnds_eq hQ p s 0).symm rfl
          (outgoing_compactUpper edge WB s).symm).trans
        (NativeCylindricalAlignedEnds.outgoingModuliHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s))))

/-- Exact signed integral class naturality on outgoing translation quotients. -/
theorem outgoingFinalModuliHomeomorph_polygonClass
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)} (q : StripModuli x y) :
    (outgoingFinalModuliHomeomorph hQ W p s b q).polygonClass =
      outgoingEndClassMap edge WB s Moved q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    dsimp only [outgoingFinalModuliHomeomorph, Homeomorph.trans_apply]
    rw [moduliEndpointTransport_mk, NativeCylindricalGraph.moduliHomeomorph_symm_mk,
      moduliTransport_mk]
    exact outgoingFinalStripHomeomorph_polygonClass hQ W p s b u.val

/-- Final-frame outgoing isolated-strip homeomorphism. -/
def outgoingFinalIsolatedHomeomorph
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)} :
    IsolatedStrip x y ≃ₜ
      IsolatedStrip (outgoingFinalChordEquiv hQ W p s b x)
        (outgoingFinalChordEquiv hQ W p s b y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s 0)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s 0)) hP
    Moved (originalUpper (R := R) edge s 0) y
  (isolatedEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.isolatedStripHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s 0) (x := cx) (y := cy)).symm.trans
      ((isolatedTransport (memberCompactEnds_eq hQ p s 0).symm rfl
          (outgoing_compactUpper edge WB s).symm).trans
        (NativeCylindricalAlignedEnds.outgoingIsolatedHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s))))

@[simp] theorem outgoingFinalIsolatedHomeomorph_val
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s 0)) Moved
      (originalUpper (R := R) edge s 0)} (q : IsolatedStrip x y) :
    (outgoingFinalIsolatedHomeomorph hQ W p s b q).val =
      outgoingFinalModuliHomeomorph hQ W p s b q.val := by
  dsimp only [outgoingFinalIsolatedHomeomorph, outgoingFinalModuliHomeomorph,
    Homeomorph.trans_apply]
  change NativeCylindricalAlignedEnds.outgoingModuliHomeomorph
      (retainedFamily hQ W p s) b C₀ (Rest s)
      ((isolatedTransport _ _ _ _).val) = _
  rw [isolatedTransport_val]
  change NativeCylindricalAlignedEnds.outgoingModuliHomeomorph
      (retainedFamily hQ W p s) b C₀ (Rest s)
      (moduliTransport _ _ _
        ((NativeCylindricalGraph.moduliHomeomorph edge _ _ _ _).symm
          ((isolatedEndpointTransport _ _ q).val))) = _
  rw [isolatedEndpointTransport_val]
  rfl

/-- Full outgoing strip-space homeomorphism back to height-Hamiltonian `Q.data p (insert edge s, true)`. -/
def outgoingFullStripHomeomorph
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} :
    Strip (Q.data p (endIndex edge s 0)) x y ≃ₜ
      Strip (retainedData hQ W p s b)
        (outgoingFullChordEquiv hQ W p s b x) (outgoingFullChordEquiv hQ W p s b y) :=
  (chordFinalFrameStripHomeomorph hωF).trans
    ((stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)).trans
      (outgoingFinalStripHomeomorph hQ W p s b))

/-- Full outgoing translation-quotient homeomorphism back to `Q.data p (insert edge s, true)`. -/
def outgoingFullModuliHomeomorph
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} :
    StripModuli x y ≃ₜ
      StripModuli (outgoingFullChordEquiv hQ W p s b x)
        (outgoingFullChordEquiv hQ W p s b y) :=
  (chordFinalFrameModuliHomeomorph hωF).trans
    ((moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)).trans
      (outgoingFinalModuliHomeomorph hQ W p s b))

/-- Full outgoing isolated-strip homeomorphism back to `Q.data p (insert edge s, true)`. -/
def outgoingFullIsolatedHomeomorph
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} :
    IsolatedStrip x y ≃ₜ
      IsolatedStrip (outgoingFullChordEquiv hQ W p s b x)
        (outgoingFullChordEquiv hQ W p s b y) :=
  (chordFinalFrameIsolatedHomeomorph hωF).trans
    ((isolatedTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)).trans
      (outgoingFinalIsolatedHomeomorph hQ W p s b))

@[simp] theorem outgoingFullIsolatedHomeomorph_val
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} (q : IsolatedStrip x y) :
    (outgoingFullIsolatedHomeomorph hQ W p s b q).val =
      outgoingFullModuliHomeomorph hQ W p s b q.val := by
  dsimp only [outgoingFullIsolatedHomeomorph, outgoingFullModuliHomeomorph,
    Homeomorph.trans_apply]
  exact (outgoingFinalIsolatedHomeomorph_val hQ W p s b _).trans
    (congrArg (outgoingFinalModuliHomeomorph hQ W p s b) (isolatedTransport_val _ _ _ _))

/-- Ambient outgoing isolated-strip finiteness holds iff full-dart end finiteness holds. -/
theorem outgoingFull_isolated_finite_iff
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))} :
    Finite (IsolatedStrip x y) ↔
      Finite (IsolatedStrip (outgoingFullChordEquiv hQ W p s b x)
        (outgoingFullChordEquiv hQ W p s b y)) :=
  (outgoingFullIsolatedHomeomorph hQ W p s b).toEquiv.finite_iff

end Outgoing

/-! ### Incoming diagonal carriers (`k = 1, 2`, every proper stage `edge ∉ s`) -/

section Incoming

variable (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters)

/-- Final-frame incoming chord fibre equivalence (`i = 0`: torus `(s, false)`;
`i = 1`: antidiagonal `(insert edge s, false)`). -/
def incomingFinalChordFibreEquiv (i : Fin 2) :
    HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
        (originalUpper (R := R) edge s i.succ) ≃
      {z : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s) //
        (z.val chordStart).1.1 =
          cobordismFixedPlanarParam (WB).incomingProfile
            (NativeCylindricalAlignedEnds.incomingParameter WB i)} :=
  (NativeCylindricalGraph.chordEquiv edge
      (memberFinalData (Q := Q) p (endIndex edge s i.succ))
      (memberFinalData_hamiltonian p (endIndex edge s i.succ))
      Moved (originalUpper (R := R) edge s i.succ)).symm.trans
    ((chordTransport (memberCompactEnds_eq hQ p s i.succ).symm rfl
        (incoming_compactUpper edge WB s he i).symm).trans
      (NativeCylindricalAlignedEnds.incomingChordEquiv (retainedFamily hQ W p s) b C₀ (Rest s) i))

/-- Insertion of a final-frame incoming full-dart chord into the ambient incoming carrier. -/
def incomingFinalChord (i : Fin 2)
    (x : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)) :
    HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s) :=
  (incomingFinalChordFibreEquiv hQ W p s he b i x).val

theorem incomingFinalChord_planar (i : Fin 2)
    (x : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)) :
    ((incomingFinalChord hQ W p s he b i x).val chordStart).1.1 =
      cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalAlignedEnds.incomingParameter WB i) :=
  (incomingFinalChordFibreEquiv hQ W p s he b i x).property

/-- Original height-Hamiltonian incoming chord fibre equivalence. -/
def incomingFullChordFibreEquiv (i : Fin 2) :
    HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
        (EndSup (endIndex edge s i.succ)) ≃
      {z : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s) //
        (z.val chordStart).1.1 =
          cobordismFixedPlanarParam (WB).incomingProfile
            (NativeCylindricalAlignedEnds.incomingParameter WB i)} :=
  (finalFrameChordEquiv (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))).trans
    ((chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)).trans
      (incomingFinalChordFibreEquiv hQ W p s he b i))

/-- Insertion of an original height-Hamiltonian incoming full-dart chord into the ambient
incoming carrier. -/
def incomingFullChord (i : Fin 2)
    (x : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))) :
    HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s) :=
  (incomingFullChordFibreEquiv hQ W p s he b i x).val

theorem incomingFullChord_planar (i : Fin 2)
    (x : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))) :
    ((incomingFullChord hQ W p s he b i x).val chordStart).1.1 =
      cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalAlignedEnds.incomingParameter WB i) :=
  (incomingFullChordFibreEquiv hQ W p s he b i x).property

/-- The two incoming crossing planar coordinates are distinct (`0 ≠ 8R·Im(rot)`). -/
theorem incoming_crossings_ne :
    cobordismFixedPlanarParam (WB).incomingProfile (WB).torusCrossing ≠
      cobordismFixedPlanarParam (WB).incomingProfile (WB).antidiagonalCrossing := by
  intro h
  have him := congrArg Complex.im h
  rw [cobordismFixedPlanarParam_im, cobordismFixedPlanarParam_im,
    ((WB).torus_level_iff _).mpr rfl, ((WB).antidiagonal_level_iff _).mpr rfl] at him
  have hpos : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  linarith

/-- Complete disjoint-sum decomposition of the actual incoming chord carrier into the
antidiagonal sphere end (`insert edge s`, upper block `U`) and the torus end (`s`, lower block `W`). -/
def incomingChordSumEquiv :
    HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s)) ⊕
      HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s) ≃
      HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s) := by
  classical
  refine
    { toFun := Sum.elim
        (fun x ↦ incomingFullChord hQ W p s he b 1 x)
        (fun y ↦ incomingFullChord hQ W p s he b 0 y)
      invFun := fun z ↦
        if hz : (z.val chordStart).1.1 =
            cobordismFixedPlanarParam (WB).incomingProfile (WB).antidiagonalCrossing then
          Sum.inl ((incomingFullChordFibreEquiv hQ W p s he b 1).symm ⟨z, hz⟩)
        else
          Sum.inr ((incomingFullChordFibreEquiv hQ W p s he b 0).symm ⟨z, by
            rcases incoming_chord_start WB (retainedData_hamiltonian_zero hQ W s p b) z with
              ⟨ht, _⟩ | ⟨ha, _⟩
            · exact ht
            · exact (hz ha).elim⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro (x | y)
    · have hx : ((incomingFullChord hQ W p s he b 1 x).val chordStart).1.1 =
          cobordismFixedPlanarParam (WB).incomingProfile (WB).antidiagonalCrossing :=
        incomingFullChord_planar hQ W p s he b 1 x
      simp only [Sum.elim_inl, dite_eq_left hx]
      exact congrArg Sum.inl ((incomingFullChordFibreEquiv hQ W p s he b 1).symm_apply_apply x)
    · have hy : ((incomingFullChord hQ W p s he b 0 y).val chordStart).1.1 =
          cobordismFixedPlanarParam (WB).incomingProfile (WB).torusCrossing :=
        incomingFullChord_planar hQ W p s he b 0 y
      have hne : ((incomingFullChord hQ W p s he b 0 y).val chordStart).1.1 ≠
          cobordismFixedPlanarParam (WB).incomingProfile (WB).antidiagonalCrossing := by
        rw [hy]
        exact incoming_crossings_ne W
      simp only [Sum.elim_inr, dite_eq_right hne]
      exact congrArg Sum.inr ((incomingFullChordFibreEquiv hQ W p s he b 0).symm_apply_apply y)
  · intro z
    by_cases hz : (z.val chordStart).1.1 =
        cobordismFixedPlanarParam (WB).incomingProfile (WB).antidiagonalCrossing
    · simp only [dite_eq_left hz, Sum.elim_inl, incomingFullChord]
      exact congrArg Subtype.val
        ((incomingFullChordFibreEquiv hQ W p s he b 1).apply_symm_apply ⟨z, hz⟩)
    · simp only [dite_eq_right hz, Sum.elim_inr, incomingFullChord]
      exact congrArg Subtype.val
        ((incomingFullChordFibreEquiv hQ W p s he b 0).apply_symm_apply ⟨z, _⟩)

/-- **Triangular zero block (`end-blocks--triangular-order`):** there is no incoming strip
of `retainedData hQ W p s b` from an antidiagonal input (`insert edge s`) to a torus output (`s`). -/
theorem incoming_anti_to_torus_isEmpty
    (x : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
      (edgeStage (insert edge s)))
    (y : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)) :
    IsEmpty (Strip (retainedData hQ W p s b)
      (incomingFullChord hQ W p s he b 1 x)
      (incomingFullChord hQ W p s he b 0 y)) := by
  apply NativeCylindricalAlignedEnds.incoming_forbidden_empty (retainedFamily hQ W p s) b C₀ (Rest s)
  · rw [incomingFullChord_planar hQ W p s he b 0 y]
    exact cobordismFixedPlanarParam_re _ _
  · rw [incomingFullChord_planar hQ W p s he b 1 x]
    exact cobordismFixedPlanarParam_re _ _

/-- Hence the forbidden `antidiagonal → torus` isolated-strip carrier is empty. -/
theorem incoming_anti_to_torus_isolated_isEmpty
    (x : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
      (edgeStage (insert edge s)))
    (y : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)) :
    IsEmpty (IsolatedStrip
      (incomingFullChord hQ W p s he b 1 x)
      (incomingFullChord hQ W p s he b 0 y)) := by
  apply NativeCylindricalAlignedEnds.incoming_forbidden_isolated_empty
    (retainedFamily hQ W p s) b C₀ (Rest s)
  · rw [incomingFullChord_planar hQ W p s he b 0 y]
    exact cobordismFixedPlanarParam_re _ _
  · rw [incomingFullChord_planar hQ W p s he b 1 x]
    exact cobordismFixedPlanarParam_re _ _

/-- Final-frame incoming diagonal strip-space homeomorphism (`memberFinalData ↔ retainedData`). -/
def incomingFinalStripHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)} :
    Strip (memberFinalData (Q := Q) p (endIndex edge s i.succ)) x y ≃ₜ
      Strip (retainedData hQ W p s b)
        (incomingFinalChord hQ W p s he b i x) (incomingFinalChord hQ W p s he b i y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s i.succ)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) y
  (stripEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.stripHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s i.succ) (input := cx) (output := cy)).symm.trans
      ((stripTransport (memberCompactEnds_eq hQ p s i.succ).symm rfl
          (incoming_compactUpper edge WB s he i).symm).trans
        (NativeCylindricalAlignedEnds.incomingStripHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s) i)))

/-- The incoming final-frame homeomorphism inserts the literal physical map along
`fullEndInclusion`. -/
theorem incomingFinalStripHomeomorph_map (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)}
    (u : Strip (memberFinalData (Q := Q) p (endIndex edge s i.succ)) x y) :
    (incomingFinalStripHomeomorph hQ W p s he b i u).map =
      (fullEndInclusion edge (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i)).hom.comp u.map := by
  ext z : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion
      (cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalAlignedEnds.incomingParameter WB i))
      ((stripTransport (memberCompactEnds_eq hQ p s i.succ).symm rfl
          (incoming_compactUpper edge WB s he i).symm
        (compactStrip edge _ (memberFinalData_hamiltonian p (endIndex edge s i.succ)) _ _
          (stripEndpointTransport _ _ u))).map z) = _
  rw [stripTransport_map]
  change NativeCylindricalDiagonal.Fibre.compactInsertion _
      (coordinates edge ((stripEndpointTransport _ _ u).map z)) = _
  rw [stripEndpointTransport_map]
  rfl

/-- Exact signed integral class naturality for incoming diagonal final-frame strips. -/
theorem incomingFinalStripHomeomorph_polygonClass (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)}
    (u : Strip (memberFinalData (Q := Q) p (endIndex edge s i.succ)) x y) :
    (incomingFinalStripHomeomorph hQ W p s he b i u).polygonClass =
      incomingEndClassMap edge WB s he Moved i u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  exact (signedClass_congr_map _ _ _ _ _ _ _
      (incomingFinalStripHomeomorph_map hQ W p s he b i u)).trans
    (signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
      (fullEndInclusion edge (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i)) id
      (fullEndInclusion_labels edge hR (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i)
        Moved (originalUpper (R := R) edge s i.succ) (Rest s)
        (incoming_compactUpper edge WB s he i))).symm

/-- Final-frame incoming diagonal translation-quotient homeomorphism. -/
def incomingFinalModuliHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)} :
    StripModuli x y ≃ₜ
      StripModuli (incomingFinalChord hQ W p s he b i x)
        (incomingFinalChord hQ W p s he b i y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s i.succ)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) y
  (moduliEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.moduliHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s i.succ) (x := cx) (y := cy)).symm.trans
      ((moduliTransport (memberCompactEnds_eq hQ p s i.succ).symm rfl
          (incoming_compactUpper edge WB s he i).symm).trans
        (NativeCylindricalAlignedEnds.incomingModuliHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s) i)))

/-- Exact signed integral class naturality on incoming diagonal translation quotients. -/
theorem incomingFinalModuliHomeomorph_polygonClass (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)} (q : StripModuli x y) :
    (incomingFinalModuliHomeomorph hQ W p s he b i q).polygonClass =
      incomingEndClassMap edge WB s he Moved i q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    dsimp only [incomingFinalModuliHomeomorph, Homeomorph.trans_apply]
    rw [moduliEndpointTransport_mk, NativeCylindricalGraph.moduliHomeomorph_symm_mk,
      moduliTransport_mk]
    exact incomingFinalStripHomeomorph_polygonClass hQ W p s he b i u.val

/-- Final-frame incoming diagonal isolated-strip homeomorphism. -/
def incomingFinalIsolatedHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)} :
    IsolatedStrip x y ≃ₜ
      IsolatedStrip (incomingFinalChord hQ W p s he b i x)
        (incomingFinalChord hQ W p s he b i y) :=
  let hP := memberFinalData_hamiltonian (Q := Q) p (endIndex edge s i.succ)
  let cx := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) x
  let cy := compactChord edge (memberFinalData (Q := Q) p (endIndex edge s i.succ)) hP
    Moved (originalUpper (R := R) edge s i.succ) y
  (isolatedEndpointTransport (fullChord_compactChord edge _ hP _ _ x).symm
      (fullChord_compactChord edge _ hP _ _ y).symm).trans
    ((NativeCylindricalGraph.isolatedStripHomeomorph edge _ hP Moved
        (originalUpper (R := R) edge s i.succ) (x := cx) (y := cy)).symm.trans
      ((isolatedTransport (memberCompactEnds_eq hQ p s i.succ).symm rfl
          (incoming_compactUpper edge WB s he i).symm).trans
        (NativeCylindricalAlignedEnds.incomingIsolatedHomeomorph
          (retainedFamily hQ W p s) b C₀ (Rest s) i)))

@[simp] theorem incomingFinalIsolatedHomeomorph_val (i : Fin 2)
    {x y : HamiltonianChord (memberFinalData (Q := Q) p (endIndex edge s i.succ)) Moved
      (originalUpper (R := R) edge s i.succ)} (q : IsolatedStrip x y) :
    (incomingFinalIsolatedHomeomorph hQ W p s he b i q).val =
      incomingFinalModuliHomeomorph hQ W p s he b i q.val := by
  dsimp only [incomingFinalIsolatedHomeomorph, incomingFinalModuliHomeomorph,
    Homeomorph.trans_apply]
  change NativeCylindricalAlignedEnds.incomingModuliHomeomorph
      (retainedFamily hQ W p s) b C₀ (Rest s) i
      ((isolatedTransport _ _ _ _).val) = _
  rw [isolatedTransport_val]
  change NativeCylindricalAlignedEnds.incomingModuliHomeomorph
      (retainedFamily hQ W p s) b C₀ (Rest s) i
      (moduliTransport _ _ _
        ((NativeCylindricalGraph.moduliHomeomorph edge _ _ _ _).symm
          ((isolatedEndpointTransport _ _ q).val))) = _
  rw [isolatedEndpointTransport_val]
  rfl

/-- Full incoming diagonal strip-space homeomorphism back to height-Hamiltonian
`Q.data p (endIndex edge s i.succ)`. -/
def incomingFullStripHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} :
    Strip (Q.data p (endIndex edge s i.succ)) x y ≃ₜ
      Strip (retainedData hQ W p s b)
        (incomingFullChord hQ W p s he b i x) (incomingFullChord hQ W p s he b i y) :=
  (chordFinalFrameStripHomeomorph hωF).trans
    ((stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)).trans
      (incomingFinalStripHomeomorph hQ W p s he b i))

/-- Full incoming diagonal translation-quotient homeomorphism back to
`Q.data p (endIndex edge s i.succ)`. -/
def incomingFullModuliHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} :
    StripModuli x y ≃ₜ
      StripModuli (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y) :=
  (chordFinalFrameModuliHomeomorph hωF).trans
    ((moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)).trans
      (incomingFinalModuliHomeomorph hQ W p s he b i))

/-- Full incoming diagonal isolated-strip homeomorphism back to
`Q.data p (endIndex edge s i.succ)`. -/
def incomingFullIsolatedHomeomorph (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} :
    IsolatedStrip x y ≃ₜ
      IsolatedStrip (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y) :=
  (chordFinalFrameIsolatedHomeomorph hωF).trans
    ((isolatedTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)).trans
      (incomingFinalIsolatedHomeomorph hQ W p s he b i))

@[simp] theorem incomingFullIsolatedHomeomorph_val (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} (q : IsolatedStrip x y) :
    (incomingFullIsolatedHomeomorph hQ W p s he b i q).val =
      incomingFullModuliHomeomorph hQ W p s he b i q.val := by
  dsimp only [incomingFullIsolatedHomeomorph, incomingFullModuliHomeomorph,
    Homeomorph.trans_apply]
  exact (incomingFinalIsolatedHomeomorph_val hQ W p s he b i _).trans
    (congrArg (incomingFinalModuliHomeomorph hQ W p s he b i) (isolatedTransport_val _ _ _ _))

/-- Ambient incoming diagonal isolated-strip finiteness holds iff full-dart end finiteness holds. -/
theorem incomingFull_isolated_finite_iff (i : Fin 2)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))} :
    Finite (IsolatedStrip x y) ↔
      Finite (IsolatedStrip (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y)) :=
  (incomingFullIsolatedHomeomorph hQ W p s he b i).toEquiv.finite_iff

end Incoming

end JainFirst.Unconditional.CylindricalEndBlocks
