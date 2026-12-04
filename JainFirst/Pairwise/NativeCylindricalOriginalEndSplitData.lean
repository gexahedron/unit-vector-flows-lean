module

public import JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
public import JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
public import JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.NativeCylindricalEndReferenceData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Original-dart end equations in the actual edge-first cylindrical datum

The selected-edge coordinate diffeomorphism and whole-form equalities are
constructed in `NativeCylindricalSelectedEdgeReindex`, not supplied as inputs.
This file transports the original full-dart zero-H final-frame end equations
through that exact map, then feeds those SAME equations to the actual edge-first
shared datum. The original prescribed references and common height parameter
are retained. No independently chosen compact equations are substituted.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalOriginalEnds

open Floer GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (e : E)

local notation "D" => Dart E
local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel D
local notation "σfull" => sphereProductForm D
local notation "RestD" => NativeCylindricalReindex.RemainingDart e
local notation "Compact" => NativeCylindricalReindex.Compact e
local notation "Icompact" => NativeCylindricalReindex.compactModel e
local notation "σcompact" => NativeCylindricalReindex.compactForm e
local notation "Fcompact" =>
  ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
    (RestD → EuclideanSpace ℝ (Fin 2)))

/-- The original full-dart end ACS is read in the constructed selected-edge
coordinates by the genuine inverse coordinate diffeomorphism. -/
def compactStructure (P : StripData σfull) (t : ℝ) :
    SmoothAlmostComplexStructure Icompact Compact :=
  SmoothAlmostComplexStructure.pullback
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (P.complexStructure.freezeSmooth t)

theorem compactStructure_smooth (P : StripData σfull) :
    ContMDiff (𝓘(ℝ).prod Icompact)
      (ModelWithCorners.prod Icompact 𝓘(ℝ, Fcompact →L[ℝ] Fcompact)) ∞
      (fun q : ℝ × Compact ↦ TotalSpace.mk' (Fcompact →L[ℝ] Fcompact)
        (E := fun x : Compact ↦ TangentSpace Icompact x →L[ℝ] TangentSpace Icompact x)
        q.2 ((compactStructure e P q.1).toEndomorphism q.2)) := by
  apply SmoothAlmostComplexStructure.contMDiff_pullback_family
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
  simpa only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] using
    P.complexStructure.contMDiff

theorem compactStructure_compatible (P : StripData σfull) (t : ℝ) :
    (σcompact).Compatible (compactStructure e P t) := by
  have h := (stripData_freezeSmooth_compatible P t).pullback
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
  change SmoothTwoForm.Compatible
    (SmoothForm.mpullback (NativeCylindricalReindex.assemble e)
      (NativeCylindricalReindex.contMDiff_assemble e) σfull : SmoothTwoForm Icompact Compact)
    (compactStructure e P t) at h
  rw [NativeCylindricalReindex.assemble_mpullback] at h
  exact h

/-- The constructed coordinate transport of the entire original end ACS family. -/
def compactFamily (P : StripData σfull) :
    ContMDiffAlmostComplexStructureFamily Icompact Compact 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff (fun q ↦ (compactStructure e P q.1).toEndomorphism q.2)
    (compactStructure_smooth e P)
    (fun q v ↦ (compactStructure e P q.1).apply_apply q.2 v)

/-- Genuine zero-H compact equations. In the application `P` is the original
final-frame end datum, whose Hamiltonian is literally zero. -/
def compactData (P : StripData σfull) : StripData σcompact where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := compactFamily e P
  tame t p v hv := by
    have hfamily (s : ℝ) (q : Compact) (w : TangentSpace Icompact q) :
        (compactFamily e P).tangentEndomorphism (s, q) w =
          (compactStructure e P s).toEndomorphism q w := by
      unfold compactFamily
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
      exact DFunLike.congr_fun
        (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (s, q)) w
    rw [hfamily]
    exact (SmoothTwoForm.tames_iff.mp (compactStructure_compatible e P t).tames) p v hv
  invariant t p v w := by
    have hfamily (s : ℝ) (q : Compact) (w : TangentSpace Icompact q) :
        (compactFamily e P).tangentEndomorphism (s, q) w =
          (compactStructure e P s).toEndomorphism q w := by
      unfold compactFamily
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
      exact DFunLike.congr_fun
        (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (s, q)) w
    rw [hfamily, hfamily]
    exact (SmoothTwoForm.invariant_iff.mp (compactStructure_compatible e P t).invariant) p v w

@[simp] theorem compactData_hamiltonian (P : StripData σfull) (t : ℝ) (x : Compact) :
    (compactData e P).hamiltonian (t, x) = 0 := rfl

/-- The original zero Hamiltonian is retained at the actual assembled full point. -/
theorem compactData_hamiltonian_original (P : StripData σfull)
    (hZero : ∀ t x, P.hamiltonian (t, x) = 0) (t : ℝ) (x : Compact) :
    (compactData e P).hamiltonian (t, x) =
      P.hamiltonian (t, NativeCylindricalReindex.assemble e x) := by
  rw [compactData_hamiltonian, hZero]

/-- Freezing the transported family gives exactly the pullback of that same
original frozen structure, at every real transverse time. -/
theorem compactData_freezeSmooth (P : StripData σfull) (t : ℝ) :
    (compactData e P).complexStructure.freezeSmooth t = compactStructure e P t := by
  ext x v
  change ((compactFamily e P).freezeSmooth t).toEndomorphism x v = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  unfold compactFamily
  exact DFunLike.congr_fun
    (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (t, x)) v

/-- The exact derivative of the actual assembly map intertwines the full
transported compact end equation with the SAME original full-dart equation. -/
theorem compactData_intertwines (P : StripData σfull) (t : ℝ) (x : Compact)
    (v : TangentSpace Icompact x) :
    mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x
        ((compactData e P).complexStructure.tangentEndomorphism (t, x) v) =
      P.complexStructure.tangentEndomorphism
        (t, NativeCylindricalReindex.assemble e x)
        (mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x v) := by
  have hRead : (compactData e P).complexStructure.tangentEndomorphism (t, x) v =
      (compactStructure e P t).toEndomorphism x v := by
    change (compactFamily e P).tangentEndomorphism (t, x) v = _
    unfold compactFamily
    rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
    exact DFunLike.congr_fun
      (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (t, x)) v
  rw [hRead]
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (P.complexStructure.freezeSmooth t) x v
  change mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x
      ((compactStructure e P t).toEndomorphism x v) =
    (P.complexStructure.freezeSmooth t).toEndomorphism
      (NativeCylindricalReindex.assemble e x)
      (mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x v) at h
  change mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x
      ((compactStructure e P t).toEndomorphism x v) = _
  rw [h, ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact (P.complexStructure.tangentEndomorphism_apply _ _).symm

/-- Exact common lower structures are transported by the same constructed
map. This identity is derived, not a desired ambient extension premise. -/
theorem compactData_common_lower (P : Fin 3 → StripData σfull)
    (J₀ : SmoothAlmostComplexStructure Ifull Full)
    (hLower : ∀ i, (P i).complexStructure.freezeSmooth 0 = J₀) (i : Fin 3) :
    (compactData e (P i)).complexStructure.freezeSmooth 0 =
      SmoothAlmostComplexStructure.pullback
        (NativeCylindricalReindex.coordinateDiffeomorph e).symm J₀ := by
  rw [compactData_freezeSmooth, compactStructure, hLower]

/-- A common lower compatibility witness is derived by the actual form
transport, rather than imposed as a new normalization assumption. -/
theorem compactLower_compatible (J₀ : SmoothAlmostComplexStructure Ifull Full)
    (h₀ : (σfull).Compatible J₀) :
    (σcompact).Compatible (SmoothAlmostComplexStructure.pullback
      (NativeCylindricalReindex.coordinateDiffeomorph e).symm J₀) := by
  have h := h₀.pullback (NativeCylindricalReindex.coordinateDiffeomorph e).symm
  change SmoothTwoForm.Compatible
    (SmoothForm.mpullback (NativeCylindricalReindex.assemble e)
      (NativeCylindricalReindex.contMDiff_assemble e) σfull : SmoothTwoForm Icompact Compact) _ at h
  rw [NativeCylindricalReindex.assemble_mpullback] at h
  exact h


section ActualReferences

variable {Jref : SmoothAlmostComplexStructure
    (JainFirst.Floer.sphereProductModel (Dart E)) ((Dart E → UnitSphere))}
  (hRef : (JainFirst.Floer.sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (JainFirst.Floer.sphereProductModel (Dart E)) ((Dart E → UnitSphere)))
  (hUpper : ∀ i, (JainFirst.Floer.sphereProductForm (Dart E)).Compatible (upper i))

/-- The original reference paths are fixed before the height is selected. -/
def originalReference (i : Finset E × Bool) : StripData σfull :=
  nativeCylindricalAlignedReferences hRef upper hUpper i

/-- The literal original height equation at the single selected parameter. -/
def originalHeightData (a : D → Vec3) (i : Finset E × Bool) : StripData σfull :=
  JainFirst.Floer.V4.sphereHeightStripData (originalReference hRef upper hUpper i) a

/-- The original final-time frame, retaining every original dart and end path. -/
def originalFinalData (a : D → Vec3) (i : Finset E × Bool) : StripData σfull :=
  JainFirst.Floer.V4.chordFinalFrameData (originalHeightData hRef upper hUpper a i)
    (sphereProductForm_isSymplectic D)

omit [DecidableEq E] in
@[simp] theorem originalFinalData_hamiltonian (a : D → Vec3)
    (i : Finset E × Bool) (t : ℝ) (x : Full) :
    (originalFinalData hRef upper hUpper a i).hamiltonian (t, x) = 0 := rfl

omit [DecidableEq E] in
/-- Common lower values are derived at ANY fixed height parameter, hence at
that same parameter chosen by the nondegeneracy and spectral selector. -/
theorem originalFinalData_common_lower (a : D → Vec3)
    (i j : Finset E × Bool) (x : Full) (v : TangentSpace Ifull x) :
    (originalFinalData hRef upper hUpper a i).complexStructure.tangentEndomorphism (0, x) v =
      (originalFinalData hRef upper hUpper a j).complexStructure.tangentEndomorphism (0, x) v := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : IsManifold Ifull ∞ Full :=
    TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2)
      (M := fun _ : Dart E ↦ UnitSphere)
  apply nativeCylindricalFinalFrame_common_lower (I := Ifull) (M := Full)
    (sphereProductForm_isSymplectic D)
    (originalHeightData hRef upper hUpper a i) (originalHeightData hRef upper hUpper a j)
    (funext fun y ↦ nativeTraceEnds_heightFlow_reference_eq
      (originalReference hRef upper hUpper i) (originalReference hRef upper hUpper j) a 1 0 y)
  intro y w
  change (originalReference hRef upper hUpper i).complexStructure.tangentEndomorphism (0, y) w =
    (originalReference hRef upper hUpper j).complexStructure.tangentEndomorphism (0, y) w
  simp only [originalReference, nativeCylindricalAlignedReferences]
  rw [nativeCylindricalEndReferenceData_lower hRef (hUpper i) le_rfl,
    nativeCylindricalEndReferenceData_lower hRef (hUpper j) le_rfl]

/-- The one actual full-dart lower structure is chosen from the SAME original
final-frame family, not independently supplied. -/
def originalLower (a : D → Vec3) : SmoothAlmostComplexStructure Ifull Full :=
  (originalFinalData hRef upper hUpper a (∅, false)).complexStructure.freezeSmooth 0

omit [DecidableEq E] in
theorem originalFinalData_freeze_zero (a : D → Vec3) (i : Finset E × Bool) :
    (originalFinalData hRef upper hUpper a i).complexStructure.freezeSmooth 0 =
      originalLower hRef upper hUpper a := by
  unfold originalLower
  apply SmoothAlmostComplexStructure.ext
  intro x v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((originalFinalData hRef upper hUpper a i).complexStructure.freeze_apply 0 x v).trans
    ((originalFinalData_common_lower hRef upper hUpper a i (∅, false) x v).trans
      ((originalFinalData hRef upper hUpper a (∅, false)).complexStructure.freeze_apply 0 x v).symm)

/-- Outgoing selected sphere and the two original incoming stage indices.
For a proper insertion `e ∉ s`, the latter are the torus and antidiagonal
ends. The definition itself retains every original stage for arbitrary `s`;
no torus interpretation is asserted when `e ∈ s`. -/
def endIndex (s : Finset E) : Fin 3 → Finset E × Bool :=
  ![(insert e s, true), (s, false), (insert e s, false)]

/-- The SAME three original final-frame equations, in proved selected-edge
compact coordinates. No new compatible end data are selected. -/
def actualCompactEnds (s : Finset E) (a : D → Vec3) (i : Fin 3) : StripData σcompact :=
  compactData e (originalFinalData hRef upper hUpper a (endIndex e s i))

def actualCompactLower (a : D → Vec3) : SmoothAlmostComplexStructure Icompact Compact :=
  SmoothAlmostComplexStructure.pullback (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (originalLower hRef upper hUpper a)

theorem actualCompactLower_compatible (a : D → Vec3) :
    (σcompact).Compatible (actualCompactLower e hRef upper hUpper a) :=
  compactLower_compatible e _ (stripData_freezeSmooth_compatible
    (originalFinalData hRef upper hUpper a (∅, false)) 0)

theorem actualCompactEnds_lower (s : Finset E) (a : D → Vec3) (i : Fin 3) :
    (actualCompactEnds e hRef upper hUpper s a i).complexStructure.freezeSmooth 0 =
      actualCompactLower e hRef upper hUpper a := by
  rw [actualCompactEnds, compactData_freezeSmooth, compactStructure,
    originalFinalData_freeze_zero]
  rfl

/-- The shared datum on the literal native edge-first ambient, built from
exactly the original chosen final-frame equations and lower structure. -/
def actualSharedData (s : Finset E) (a : D → Vec3) (c : ℝ) :
    StripData (NativeCylindricalEdgeFirst.edgeForm RestD) :=
  NativeCylindricalEdgeFirst.data RestD
    (actualCompactLower_compatible e hRef upper hUpper a)
    (actualCompactEnds e hRef upper hUpper s a) c

/-- The constructed datum is globally zero-H on the actual native form. -/
@[simp] theorem actualSharedData_hamiltonian (s : Finset E) (a : D → Vec3) (c t : ℝ)
    (p : CobordismFixedBoundaryAmbient (RestD → UnitSphere)) :
    (actualSharedData e hRef upper hUpper s a c).hamiltonian (t, p) = 0 := rfl

/-- Whole chosen fibres retain the original full-dart zero-H equation under
the proved coordinate assembly.  This is stronger than an abstract end-ACS
identification: the derivative intertwines the SAME original physical end. -/
theorem actualSharedData_at_selected_end {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : D → Vec3)
    (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel RestD))
      ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    let A := actualSharedData e hRef upper hUpper s a (R * horizontalTraceRotation.im)
    let P := originalFinalData hRef upper hUpper a (endIndex e s i)
    let p := ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)
    A.hamiltonian (t, p) = P.hamiltonian (t, NativeCylindricalReindex.assemble e x) ∧
      (A.complexStructure.tangentEndomorphism (t, p) v).1.1 = Complex.I * v.1.1 ∧
      mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x
        ((A.complexStructure.tangentEndomorphism (t, p) v).1.2,
          (A.complexStructure.tangentEndomorphism (t, p) v).2) =
        P.complexStructure.tangentEndomorphism
          (t, NativeCylindricalReindex.assemble e x)
          (mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x (v.1.2, v.2)) := by
  dsimp only
  have h := NativeCylindricalEdgeFirst.data_at_selected_end RestD
    (actualCompactLower_compatible e hRef upper hUpper a)
    (actualCompactEnds e hRef upper hUpper s a) W (fun _ _ _ ↦ rfl) i t x v
  refine ⟨?_, ?_, ?_⟩
  · rw [actualSharedData_hamiltonian, originalFinalData_hamiltonian]
  · exact congrArg (fun w ↦ w.1.1) h.2
  · have hCompact :
        (((actualSharedData e hRef upper hUpper s a
          (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism
            (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v).1.2,
          ((actualSharedData e hRef upper hUpper s a
            (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism
              (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v).2) =
        (actualCompactEnds e hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2) := by
      have hProjected := congrArg
        (fun w : (ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
            (RestD → EuclideanSpace ℝ (Fin 2)) ↦ (w.1.2, w.2)) h.2
      convert! (transparency := .all) (postTransparency := .all) hProjected using 0
    have hMap := congrArg
      (fun w : Fcompact ↦ mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x w)
      hCompact
    have hOriginal := compactData_intertwines e
      (originalFinalData hRef upper hUpper a (endIndex e s i)) t x (v.1.2, v.2)
    convert! (transparency := .all) (postTransparency := .all) (hMap.trans hOriginal) using 0

/-- All points of both actual lower curves, and the complete moving family,
carry the SAME constructed lower compact structure. -/
theorem actualSharedData_at_moving_lower {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : D → Vec3)
    (r x : ℝ) (m : Compact)
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel RestD))
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) :
    let A := actualSharedData e hRef upper hUpper s a (R * horizontalTraceRotation.im)
    let J₀ := actualCompactLower e hRef upper hUpper a
    A.complexStructure.tangentEndomorphism
      (0, ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) v =
      ((Complex.I * v.1.1, (J₀.toEndomorphism m (v.1.2, v.2)).1),
        (J₀.toEndomorphism m (v.1.2, v.2)).2) :=
  NativeCylindricalEdgeFirst.data_at_moving_lower RestD
    (actualCompactLower_compatible e hRef upper hUpper a)
    (actualCompactEnds e hRef upper hUpper s a) W
    (actualCompactEnds_lower e hRef upper hUpper s a) r x m v


/-- The lower readback also intertwines the SAME original full-dart lower
structure, along every point of the complete moving graph family. -/
theorem actualSharedData_moving_lower_intertwines {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : D → Vec3)
    (r x : ℝ) (m : Compact)
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel RestD))
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) :
    let A := actualSharedData e hRef upper hUpper s a (R * horizontalTraceRotation.im)
    let p := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)
    mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m
      ((A.complexStructure.tangentEndomorphism (0, p) v).1.2,
        (A.complexStructure.tangentEndomorphism (0, p) v).2) =
      (originalLower hRef upper hUpper a).toEndomorphism
        (NativeCylindricalReindex.assemble e m)
        (mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m (v.1.2, v.2)) := by
  dsimp only
  rw [actualSharedData_at_moving_lower e hRef upper hUpper W s a r x m v]
  change mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m
      ((actualCompactLower e hRef upper hUpper a).toEndomorphism m (v.1.2, v.2)) = _
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (originalLower hRef upper hUpper a) m (v.1.2, v.2)

/-- The actual native PDE for the constructed SAME-data cylindrical datum
has holomorphic planar projection on the entire open strip. -/
theorem actualSharedData_projected_strip_analyticAt (s : Finset E) (a : D → Vec3) (c : ℝ)
    {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (RestD → UnitSphere))}
    {input output : HamiltonianChord
      (actualSharedData e hRef upper hUpper s a c) L₀ L₁}
    (u : Strip (actualSharedData e hRef upper hUpper s a c) input output) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (NativePlanarBarrier.complexStripMap
      (NativePlanarProjection.projectedMap (NativeCylindricalEdgeFirst.planarProjection RestD) u)) z :=
  NativeCylindricalEdgeFirst.projected_strip_analyticAt RestD
    (actualCompactLower_compatible e hRef upper hUpper a)
    (actualCompactEnds e hRef upper hUpper s a) c u hz

omit [DecidableEq E] in
/-- The selected upper structures are still the prescribed original ones at
the full time-one boundary, even after the one height parameter is fixed. -/
theorem originalFinalData_upper (a : D → Vec3) (i : Finset E × Bool)
    (x : Full) (v : TangentSpace Ifull x) :
    (originalFinalData hRef upper hUpper a i).complexStructure.tangentEndomorphism (1, x) v =
      (upper i).toEndomorphism x v := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : IsManifold Ifull ∞ Full :=
    TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2)
      (M := fun _ : Dart E ↦ UnitSphere)
  rw [originalFinalData, nativeCylindricalFinalFrame_upper (I := Ifull) (M := Full)]
  change (originalReference hRef upper hUpper i).complexStructure.tangentEndomorphism (1, x) v = _
  simpa only [originalReference, nativeCylindricalAlignedReferences] using
    nativeCylindricalEndReferenceData_upper hRef (hUpper i) le_rfl x v

variable {V : Type} [Fintype V] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- One selector provides the original nondegenerate full end family and
common spectral weight, while the shared native cylindrical datum is
constructed from those VERY SAME final-frame equations at that same height.
The pointwise whole-end and moving-lower readbacks above therefore apply to
this returned datum without merging unrelated existential choices. The
spectral records here remain those of the ORIGINAL end equations; transport
of weighted end-model records to the reindexed cylindrical datum is separate. -/
theorem exists_actualSharedData_with_original_spectral_ends {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (s : Finset E) :
    ∃ a : D → Vec3,
      let P := originalHeightData hRef upper hUpper a
      (∀ i : Finset E × Bool, NondegeneratePair
        (I₀ := (graphBranes G φ Floer.V2.Label.vertex).model)
        (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
        (P i) (sphereProductForm_isSymplectic D).isNondegenerate
        (graphBranes G φ Floer.V2.Label.vertex).embedding
        (nativeTraceEndStageBrane hR hsmall e i).embedding (JainFirst.Floer.V4.chordFlow (P i) 0)) ∧
      (∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i)) ∧
      ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR hsmall e (P i) i → ℝ,
        (∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
          EndSpectralRealization (P i) (graphBranes G φ Floer.V2.Label.vertex)
            (nativeTraceEndStageBrane hR hsmall e i) (JainFirst.Floer.V4.chordFlow (P i) 0) g (gap i g)) ∧
        ∃ A : StripData (NativeCylindricalEdgeFirst.edgeForm RestD),
          A = actualSharedData e hRef upper hUpper s a (R * horizontalTraceRotation.im) ∧
          (∀ t p, A.hamiltonian (t, p) = 0) ∧
          (∀ t p (v : TangentSpace
            (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
              (sphereProductModel RestD)) p),
            (A.complexStructure.tangentEndomorphism (t, p) v).1.1 = Complex.I * v.1.1) := by
  obtain ⟨a, hNd, hFinite, δ, hδ, gap, hSpectral⟩ :=
    exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences
      G φ hR hsmall e (originalReference hRef upper hUpper)
  refine ⟨a, hNd, hFinite, δ, hδ, gap, hSpectral,
    actualSharedData e hRef upper hUpper s a (R * horizontalTraceRotation.im), rfl,
    fun _ _ ↦ rfl, ?_⟩
  intro t p v
  exact NativeCylindricalEdgeFirst.data_planar_block RestD
    (actualCompactLower_compatible e hRef upper hUpper a)
    (actualCompactEnds e hRef upper hUpper s a) _ t p v

end ActualReferences

end JainFirst.Pairwise.NativeCylindricalOriginalEnds
