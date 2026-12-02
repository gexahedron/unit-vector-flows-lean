module

public import JainFirst.Pairwise.NativeTraceCoreEmbedding
public import JainFirst.Pairwise.CollaredSurgeryEnd

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle DoubleMappingCylinder

set_option backward.isDefEq.respectTransparency false

/-- The retained planar coordinate on either complete finite incoming collar.
Its attaching face is at `6R+1`, and its external end is at `6R+2`. -/
def traceCollarCoordinate (R : ℝ) (s : I) : ℝ := 6 * R + 2 - s

@[simp] theorem traceCollarCoordinate_one (R : ℝ) :
    traceCollarCoordinate R 1 = 6 * R + 1 := by
  simp [traceCollarCoordinate]
  ring

@[simp] theorem traceCollarCoordinate_zero (R : ℝ) :
    traceCollarCoordinate R 0 = 6 * R + 2 := by simp [traceCollarCoordinate]

theorem traceCollarCoordinate_ge (R : ℝ) (s : I) :
    6 * R + 1 ≤ traceCollarCoordinate R s := by
  dsimp [traceCollarCoordinate]
  linarith [s.property.2]

theorem traceCollarCoordinate_gt {R : ℝ} (hR : 0 < R) (s : I) :
    5 * R < traceCollarCoordinate R s := by
  have h := traceCollarCoordinate_ge R s
  linarith

theorem traceCollarCoordinate_injective (R : ℝ) :
    Function.Injective (traceCollarCoordinate R) := by
  intro s t h
  apply Subtype.ext
  dsimp [traceCollarCoordinate] at h
  linarith

theorem traceCollarCoordinate_eq_iff (R : ℝ) (s : I) :
    traceCollarCoordinate R s = 6 * R + 1 ↔ s = 1 := by
  rw [← traceCollarCoordinate_one R]
  exact (traceCollarCoordinate_injective R).eq_iff

/-- The full torus product collar in the actual ambient manifold. -/
def nativeTraceTorusCollar (R : ℝ) : C(Torus × I, ℂ × (UnitSphere × UnitSphere)) :=
  ⟨fun p => (incomingFacePlanar R (-1) horizontalTraceRotation
      (traceCollarCoordinate R p.2), torusAmbient p.1), by
    apply Continuous.prodMk
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun p : Torus × I =>
          (-horizontalTraceRotation.im * (2 * traceCollarCoordinate R p.2 - 4 * R * (-1 + 1)),
            4 * R * (-1 + 1) * horizontalTraceRotation.im)) by
              dsimp [traceCollarCoordinate]; fun_prop)
    · fun_prop⟩

/-- The full sphere product collar, including both poles. -/
def nativeTraceSphereCollar (R : ℝ) : C(UnitSphere × I, ℂ × (UnitSphere × UnitSphere)) :=
  ⟨fun p => (incomingFacePlanar R 1 horizontalTraceRotation
      (traceCollarCoordinate R p.2), sphereAmbient p.1), by
    apply Continuous.prodMk
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun p : UnitSphere × I =>
          (-horizontalTraceRotation.im * (2 * traceCollarCoordinate R p.2 - 4 * R * (1 + 1)),
            4 * R * (1 + 1) * horizontalTraceRotation.im)) by
              dsimp [traceCollarCoordinate]; fun_prop)
    · fun_prop⟩

theorem nativeTraceTorusCollar_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (nativeTraceTorusCollar R) := by
  intro p q he
  apply Prod.ext
  · exact torusAmbient_injective (congrArg Prod.snd he)
  · apply traceCollarCoordinate_injective R
    have hb := congrArg (fun z : ℂ × (UnitSphere × UnitSphere) =>
      (horizontalTraceRotation⁻¹ * z.1).re) he
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R (-1) horizontalTraceRotation
      (traceCollarCoordinate R p.2)).re =
      (horizontalTraceRotation⁻¹ * incomingFacePlanar R (-1) horizontalTraceRotation
      (traceCollarCoordinate R q.2)).re at hb
    simpa only [incomingFacePlanar_base hR (-1) (by norm_num)
      horizontalTraceRotation_re horizontalTraceRotation_ne_zero _
      (traceCollarCoordinate_gt hR _)] using hb

theorem nativeTraceSphereCollar_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (nativeTraceSphereCollar R) := by
  intro p q he
  apply Prod.ext
  · exact sphereAmbient_injective (congrArg Prod.snd he)
  · apply traceCollarCoordinate_injective R
    have hb := congrArg (fun z : ℂ × (UnitSphere × UnitSphere) =>
      (horizontalTraceRotation⁻¹ * z.1).re) he
    change (horizontalTraceRotation⁻¹ * incomingFacePlanar R 1 horizontalTraceRotation
      (traceCollarCoordinate R p.2)).re =
      (horizontalTraceRotation⁻¹ * incomingFacePlanar R 1 horizontalTraceRotation
      (traceCollarCoordinate R q.2)).re at hb
    simpa only [incomingFacePlanar_base hR 1 (by norm_num)
      horizontalTraceRotation_re horizontalTraceRotation_ne_zero _
      (traceCollarCoordinate_gt hR _)] using hb

theorem nativeTraceCollars_ne {R : ℝ} (hR : 0 < R)
    (p : Torus × I) (q : UnitSphere × I) :
    nativeTraceTorusCollar R p ≠ nativeTraceSphereCollar R q := by
  intro he
  have hi := congrArg (fun z : ℂ × (UnitSphere × UnitSphere) => z.1.im) he
  have hn := horizontalTraceRotation_im_pos
  change 4 * R * (-1 + 1) * horizontalTraceRotation.im =
    4 * R * (1 + 1) * horizontalTraceRotation.im at hi
  nlinarith

/-- The complete finite collared handle domain. -/
abbrev NativeTraceCollaredDomain := Collared torusAttach sphereAttach

/-- The already embedded native rectangle, used as the middle piece. -/
def canonicalNativeTraceHandleMap {R : ℝ} (hR : 0 < R) :
    C(I × Annulus, ℂ × (UnitSphere × UnitSphere)) :=
  (canonicalNativeTraceCoreMap hR).comp (handle torusAttach sphereAttach)

@[simp] theorem canonicalNativeTraceHandleMap_zero {R : ℝ} (hR : 0 < R) (a : Annulus) :
    canonicalNativeTraceHandleMap hR (0,a) = nativeTraceTorusCollar R (torusAttach a,1) := by
  change canonicalNativeTraceCoreMap hR (handle torusAttach sphereAttach (0,a)) = _
  rw [handle_zero]
  change nativeTraceTorusEnd R horizontalTraceRotation (6 * R + 1) (torusAttach a) = _
  simp [nativeTraceTorusCollar, traceCollarCoordinate_one, nativeTraceTorusEnd]

@[simp] theorem canonicalNativeTraceHandleMap_one {R : ℝ} (hR : 0 < R) (a : Annulus) :
    canonicalNativeTraceHandleMap hR (1,a) = nativeTraceSphereCollar R (sphereAttach a,1) := by
  change canonicalNativeTraceCoreMap hR (handle torusAttach sphereAttach (1,a)) = _
  rw [handle_one]
  change nativeTraceSphereEnd R horizontalTraceRotation (6 * R + 1) (sphereAttach a) = _
  simp [nativeTraceSphereCollar, traceCollarCoordinate_one, nativeTraceSphereEnd]

/-- All three actual ambient maps glue on their computed annular faces. -/
def nativeTraceCollaredMap {R : ℝ} (hR : 0 < R) :
    C(NativeTraceCollaredDomain, ℂ × (UnitSphere × UnitSphere)) :=
  lift (nativeTraceTorusCollar R) (canonicalNativeTraceHandleMap hR)
    (nativeTraceSphereCollar R)
    (canonicalNativeTraceHandleMap_zero hR) (canonicalNativeTraceHandleMap_one hR)

@[simp] theorem nativeTraceCollaredMap_left {R : ℝ} (hR : 0 < R) (p : Torus × I) :
    nativeTraceCollaredMap hR (left (collarAttach torusAttach) (collarAttach sphereAttach) p) =
      nativeTraceTorusCollar R p := rfl

@[simp] theorem nativeTraceCollaredMap_handle {R : ℝ} (hR : 0 < R) (p : I × Annulus) :
    nativeTraceCollaredMap hR (handle (collarAttach torusAttach) (collarAttach sphereAttach) p) =
      canonicalNativeTraceHandleMap hR p := rfl

@[simp] theorem nativeTraceCollaredMap_right {R : ℝ} (hR : 0 < R) (p : UnitSphere × I) :
    nativeTraceCollaredMap hR (right (collarAttach torusAttach) (collarAttach sphereAttach) p) =
      nativeTraceSphereCollar R p := rfl

/-- The shortened core is retained pointwise inside the actual collared image. -/
theorem nativeTraceCollaredMap_section {R : ℝ} (hR : 0 < R) (p : Core) :
    nativeTraceCollaredMap hR (collarSection torusAttach sphereAttach p) =
      canonicalNativeTraceCoreMap hR p := by
  induction p using DoubleMappingCylinder.ind with
  | hl x =>
    change nativeTraceTorusCollar R (x,1) = nativeTraceTorusEnd R horizontalTraceRotation (6 * R + 1) x
    simp [nativeTraceTorusCollar, traceCollarCoordinate_one, nativeTraceTorusEnd]
  | hh p => rfl
  | hr x =>
    change nativeTraceSphereCollar R (x,1) = nativeTraceSphereEnd R horizontalTraceRotation (6 * R + 1) x
    simp [nativeTraceSphereCollar, traceCollarCoordinate_one, nativeTraceSphereEnd]

end JainFirst.Pairwise.GraphTrace
