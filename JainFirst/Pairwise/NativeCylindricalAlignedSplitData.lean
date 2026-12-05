module

public import JainFirst.Pairwise.NativeCylindricalAlignedReferences
public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual cylindrical datum for arbitrary aligned end references

Every full original end path is retained. The selected-edge coordinate map,
zero-Hamiltonian final frame, lower slice and full compact end equations are
constructed at the supplied height. The construction uses only the actual
boundary slices of the references and never selects a new height.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAligned

open Floer GraphTrace NativeInterface.V2 NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (e : E)
  (B : AlignedEndReferences E)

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

/-- The original reference paths are fixed before the height is selected. -/
def originalReference (i : Finset E × Bool) : StripData σfull :=
  B.reference i

/-- The literal original height equation at the single selected parameter. -/
def originalHeightData (a : D → Vec3) (i : Finset E × Bool) : StripData σfull :=
  JainFirst.Floer.V4.sphereHeightStripData (originalReference B i) a

/-- The original final-time frame, retaining every original dart and end path. -/
def originalFinalData (a : D → Vec3) (i : Finset E × Bool) : StripData σfull :=
  JainFirst.Floer.V4.chordFinalFrameData (originalHeightData B a i)
    (sphereProductForm_isSymplectic D)

omit [DecidableEq E] in
@[simp] theorem originalFinalData_hamiltonian (a : D → Vec3)
    (i : Finset E × Bool) (t : ℝ) (x : Full) :
    (originalFinalData B a i).hamiltonian (t, x) = 0 := rfl

omit [DecidableEq E] in
/-- Common lower values are derived at ANY fixed height parameter, hence at
that same parameter chosen by the nondegeneracy and spectral selector. -/
theorem originalFinalData_common_lower (a : D → Vec3)
    (i j : Finset E × Bool) (x : Full) (v : TangentSpace Ifull x) :
    (originalFinalData B a i).complexStructure.tangentEndomorphism (0, x) v =
      (originalFinalData B a j).complexStructure.tangentEndomorphism (0, x) v := by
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
    (originalHeightData B a i) (originalHeightData B a j)
    (funext fun y ↦ nativeTraceEnds_heightFlow_reference_eq
      (originalReference B i) (originalReference B j) a 1 0 y)
  intro y w
  change (originalReference B i).complexStructure.tangentEndomorphism (0, y) w =
    (originalReference B j).complexStructure.tangentEndomorphism (0, y) w
  change (B.reference i).complexStructure.tangentEndomorphism (0, y) w =
    (B.reference j).complexStructure.tangentEndomorphism (0, y) w
  rw [B.reference_lower_apply, B.reference_lower_apply]

/-- The one actual full-dart lower structure is chosen from the SAME original
final-frame family, not independently supplied. -/
def originalLower (a : D → Vec3) : SmoothAlmostComplexStructure Ifull Full :=
  (originalFinalData B a (∅, false)).complexStructure.freezeSmooth 0

omit [DecidableEq E] in
theorem originalFinalData_freeze_zero (a : D → Vec3) (i : Finset E × Bool) :
    (originalFinalData B a i).complexStructure.freezeSmooth 0 =
      originalLower B a := by
  unfold originalLower
  apply SmoothAlmostComplexStructure.ext
  intro x v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((originalFinalData B a i).complexStructure.freeze_apply 0 x v).trans
    ((originalFinalData_common_lower B a i (∅, false) x v).trans
      ((originalFinalData B a (∅, false)).complexStructure.freeze_apply 0 x v).symm)

/-- The SAME three original final-frame equations, in proved selected-edge
compact coordinates. No new compatible end data are selected. -/
def actualCompactEnds (s : Finset E) (a : D → Vec3) (i : Fin 3) : StripData σcompact :=
  compactData e (originalFinalData B a (endIndex e s i))

def actualCompactLower (a : D → Vec3) : SmoothAlmostComplexStructure Icompact Compact :=
  SmoothAlmostComplexStructure.pullback (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (originalLower B a)

theorem actualCompactLower_compatible (a : D → Vec3) :
    (σcompact).Compatible (actualCompactLower e B a) :=
  compactLower_compatible e _ (stripData_freezeSmooth_compatible
    (originalFinalData B a (∅, false)) 0)

theorem actualCompactEnds_lower (s : Finset E) (a : D → Vec3) (i : Fin 3) :
    (actualCompactEnds e B s a i).complexStructure.freezeSmooth 0 =
      actualCompactLower e B a := by
  rw [actualCompactEnds, compactData_freezeSmooth, compactStructure,
    originalFinalData_freeze_zero]
  rfl

/-- The shared datum on the literal native edge-first ambient, built from
exactly the original chosen final-frame equations and lower structure. -/
def actualSharedData (s : Finset E) (a : D → Vec3) (c : ℝ) :
    StripData (NativeCylindricalEdgeFirst.edgeForm RestD) :=
  NativeCylindricalEdgeFirst.data RestD
    (actualCompactLower_compatible e B a)
    (actualCompactEnds e B s a) c

/-- The constructed datum is globally zero-H on the actual native form. -/
@[simp] theorem actualSharedData_hamiltonian (s : Finset E) (a : D → Vec3) (c t : ℝ)
    (p : CobordismFixedBoundaryAmbient (RestD → UnitSphere)) :
    (actualSharedData e B s a c).hamiltonian (t, p) = 0 := rfl

/-- Whole chosen fibres retain the original full-dart zero-H equation under
the proved coordinate assembly.  This is stronger than an abstract end-ACS
identification: the derivative intertwines the SAME original physical end. -/
theorem actualSharedData_at_selected_end {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : D → Vec3)
    (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel RestD))
      ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    let A := actualSharedData e B s a (R * horizontalTraceRotation.im)
    let P := originalFinalData B a (endIndex e s i)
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
    (actualCompactLower_compatible e B a)
    (actualCompactEnds e B s a) W (fun _ _ _ ↦ rfl) i t x v
  refine ⟨?_, ?_, ?_⟩
  · rw [actualSharedData_hamiltonian, originalFinalData_hamiltonian]
  · exact congrArg (fun w ↦ w.1.1) h.2
  · have hCompact :
        (((actualSharedData e B s a
          (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism
            (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v).1.2,
          ((actualSharedData e B s a
            (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism
              (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v).2) =
        (actualCompactEnds e B s a i).complexStructure.tangentEndomorphism
          (t, x) (v.1.2, v.2) := by
      have hProjected := congrArg
        (fun w : (ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
            (RestD → EuclideanSpace ℝ (Fin 2)) ↦ (w.1.2, w.2)) h.2
      convert! (transparency := .all) (postTransparency := .all) hProjected using 0
    have hMap := congrArg
      (fun w : Fcompact ↦ mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) x w)
      hCompact
    have hOriginal := compactData_intertwines e
      (originalFinalData B a (endIndex e s i)) t x (v.1.2, v.2)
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
    let A := actualSharedData e B s a (R * horizontalTraceRotation.im)
    let J₀ := actualCompactLower e B a
    A.complexStructure.tangentEndomorphism
      (0, ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) v =
      ((Complex.I * v.1.1, (J₀.toEndomorphism m (v.1.2, v.2)).1),
        (J₀.toEndomorphism m (v.1.2, v.2)).2) :=
  NativeCylindricalEdgeFirst.data_at_moving_lower RestD
    (actualCompactLower_compatible e B a)
    (actualCompactEnds e B s a) W
    (actualCompactEnds_lower e B s a) r x m v


/-- The lower readback also intertwines the SAME original full-dart lower
structure, along every point of the complete moving graph family. -/
theorem actualSharedData_moving_lower_intertwines {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a : D → Vec3)
    (r x : ℝ) (m : Compact)
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel RestD))
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) :
    let A := actualSharedData e B s a (R * horizontalTraceRotation.im)
    let p := ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)
    mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m
      ((A.complexStructure.tangentEndomorphism (0, p) v).1.2,
        (A.complexStructure.tangentEndomorphism (0, p) v).2) =
      (originalLower B a).toEndomorphism
        (NativeCylindricalReindex.assemble e m)
        (mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m (v.1.2, v.2)) := by
  dsimp only
  rw [actualSharedData_at_moving_lower e B W s a r x m v]
  change mfderiv Icompact Ifull (NativeCylindricalReindex.assemble e) m
      ((actualCompactLower e B a).toEndomorphism m (v.1.2, v.2)) = _
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (NativeCylindricalReindex.coordinateDiffeomorph e).symm
    (originalLower B a) m (v.1.2, v.2)

/-- The actual native PDE for the constructed SAME-data cylindrical datum
has holomorphic planar projection on the entire open strip. -/
theorem actualSharedData_projected_strip_analyticAt (s : Finset E) (a : D → Vec3) (c : ℝ)
    {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (RestD → UnitSphere))}
    {input output : HamiltonianChord
      (actualSharedData e B s a c) L₀ L₁}
    (u : Strip (actualSharedData e B s a c) input output) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (NativePlanarBarrier.complexStripMap
      (NativePlanarProjection.projectedMap (NativeCylindricalEdgeFirst.planarProjection RestD) u)) z :=
  NativeCylindricalEdgeFirst.projected_strip_analyticAt RestD
    (actualCompactLower_compatible e B a)
    (actualCompactEnds e B s a) c u hz

omit [DecidableEq E] in
/-- The selected upper structures are still the prescribed original ones at
the full time-one boundary, even after the one height parameter is fixed. -/
theorem originalFinalData_upper (a : D → Vec3) (i : Finset E × Bool)
    (x : Full) (v : TangentSpace Ifull x) :
    (originalFinalData B a i).complexStructure.tangentEndomorphism (1, x) v =
      (B.upper i).toEndomorphism x v := by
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
  change (originalReference B i).complexStructure.tangentEndomorphism (1, x) v = _
  exact B.reference_upper_apply i x v


end JainFirst.Pairwise.NativeCylindricalAligned
