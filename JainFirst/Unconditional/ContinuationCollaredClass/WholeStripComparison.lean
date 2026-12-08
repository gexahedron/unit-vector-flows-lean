module

public import JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail
public import JainFirst.Pairwise.NativeContinuationEndpointActualChain
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# The actual capped window and the same whole collared strip

The endpoint caps are contracted to the compact tails in their retained
centred charts, with the original endpoint sewing fixed throughout.  The
three resulting longitudinal restrictions reassemble the same whole square.
Thus the conclusion is a class identification constructed from geometry,
not an assumed homotopy or an assumed class equation.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer _root_.JainFirst.Pairwise.GraphTrace _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.NativeCylindricalSelectedComparison
  _root_.JainFirst.Pairwise.NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The literal compact coordinate of the original affine physical window. -/
def physicalWindowCoordinate (a b : ℝ) : C(CI,CI) where
  toFun s := stripParameter (a + (b - a) * (s : ℝ))
  continuous_toFun := continuous_stripParameter.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))

@[simp] theorem physicalWindowCoordinate_zero (a b : ℝ) :
    physicalWindowCoordinate a b 0 = stripParameter a := by
  simp [physicalWindowCoordinate]

@[simp] theorem physicalWindowCoordinate_one (a b : ℝ) :
    physicalWindowCoordinate a b 1 = stripParameter b := by
  change stripParameter (a + (b - a) * (1 : ℝ)) = stripParameter b
  apply congrArg stripParameter
  ring

/-- A physical negative clock plateau extends over its original compact
endpoint.  The endpoint value is retained explicitly. -/
theorem compact_negative_clock_plateau {clock : CI → ℝ} {a e : ℝ}
    (hzero : clock chordStart = e)
    (hphysical : ∀ s ≤ a, clock (stripParameter s) = e)
    (c : CI) (hc : c ≤ stripParameter a) : clock c = e := by
  rcases param_cases c with rfl | rfl | ⟨s,rfl⟩
  · exact hzero
  · exact ((V4.stripParameter_val_mem_Ioo a).2.not_ge hc).elim
  · exact hphysical s (stripParameter_strictMono.le_iff_le.mp hc)

/-- The analogous literal compact positive clock plateau. -/
theorem compact_positive_clock_plateau {clock : CI → ℝ} {b e : ℝ}
    (hone : clock chordFinish = e)
    (hphysical : ∀ s, b ≤ s → clock (stripParameter s) = e)
    (c : CI) (hc : stripParameter b ≤ c) : clock c = e := by
  rcases param_cases c with rfl | rfl | ⟨s,rfl⟩
  · exact ((V4.stripParameter_val_mem_Ioo b).1.not_ge hc).elim
  · exact hone
  · exact hphysical s (stripParameter_strictMono.le_iff_le.mp hc)

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))} {D : ContinuationData form}
  {lower upper : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock : CI → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lower upper input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The literal actual three-piece capped window represents the class of
the SAME transversely flattened whole collar.  The full exterior paths and
both attaching paths are fixed in the constructed homotopies. -/
theorem actual_cappedWindow_class_eq_whole
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart)
    (a b : ℝ)
    (hTailMinus : ∀ s ≤ a, ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap u.map (s,t) ∈ ψminus.source ∧
        ‖ψminus (stripMap u.map (s,t))‖ < Gminus.radius)
    (hTailPlus : ∀ s, b ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      stripMap u.map (s,t) ∈ ψplus.source ∧
        ‖ψplus (stripMap u.map (s,t))‖ < Gplus.radius)
    (hClockMinus : ∀ c ≤ stripParameter a, clock c = clock chordStart)
    (hClockPlus : ∀ c, stripParameter b ≤ c → clock c = clock chordFinish)
    (C : SmoothCappedWindow I
      (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U))
    (hnegative : ∀ z, C.negative z =
      endpointSewnCap W (clock chordStart) (stripChartCap ψminus (stripMap u.map) a) z)
    (hwindow : ∀ z, C.window z = actualSewnWindow W clock u a b z)
    (hpositive : ∀ z, C.positive z =
      endpointSewnCap W (clock chordFinish) (stripChartCap ψplus (stripMap u.map) b) z) :
    C.polygonClass = actualSewnWholeClass W hclock u L U hLower hUpper := by
  let rN := negativeTailCoordinate (stripParameter a)
  let rW := physicalWindowCoordinate a b
  let rP := positiveTailCoordinate (stripParameter b)
  let Q := actualSewnWholeSquare W hclock u L hLower
  let Gm := Gminus.relabel (hLower chordStart) (hUpper chordStart)
  let Gp := Gplus.relabel (hLower chordFinish) (hUpper chordFinish)
  have hN (s t : CI) : u.map (rN s,t) ∈ ψminus.source ∧
      ‖ψminus (u.map (rN s,t))‖ < Gm.radius :=
    compact_negative_tail_in_chart u Gminus hendMinus hTailMinus (rN s)
      (negativeTailCoordinate_le _ _) t
  have hP (s t : CI) : u.map (rP s,t) ∈ ψplus.source ∧
      ‖ψplus (u.map (rP s,t))‖ < Gp.radius :=
    compact_positive_tail_in_chart u Gplus hendPlus hTailPlus (rP s)
      (le_positiveTailCoordinate _ _) t
  have hNclock (s : CI) : clock (rN s) = clock chordStart :=
    hClockMinus _ (negativeTailCoordinate_le _ _)
  have hPclock (s : CI) : clock (rP s) = clock chordFinish :=
    hClockPlus _ (le_positiveTailCoordinate _ _)
  have hStart : (0 : CI) = chordStart := by
    apply Subtype.ext
    rfl
  have hFinish : (1 : CI) = chordFinish := by
    apply Subtype.ext
    rfl
  have hNcenter (t : CI) : u.map (rN 0,t) = output chordStart := by
    change u.map (negativeTailCoordinate (stripParameter a) 0,t) = _
    rw [negativeTailCoordinate_zero,hStart,u.atOutput,hendMinus]
  have hPcenter (t : CI) : u.map (rP 0,t) = input chordStart := by
    change u.map (positiveTailCoordinate (stripParameter b) 0,t) = _
    rw [positiveTailCoordinate_zero,hFinish,u.atInput,hendPlus]
  have hn := signedCapClass_eq_whole_compact_tail W hclock u hLower hUpper
    rN (clock chordStart) hNclock Gm (fun s t ↦ (hN s t).1)
    (fun s t ↦ (hN s t).2) a (negativeTailCoordinate_one _) hNcenter
    C.negativeSquare (fun s t ↦ hnegative (s,t))
    (fun s ↦ C.negative_lower s) (fun s ↦ C.negative_upper s)
  have hp := signedCapClass_eq_whole_compact_tail W hclock u hLower hUpper
    rP (clock chordFinish) hPclock Gp (fun s t ↦ (hP s t).1)
    (fun s t ↦ (hP s t).2) b (positiveTailCoordinate_one _) hPcenter
    C.positiveSquare (fun s t ↦ hpositive (s,t))
    (fun s ↦ C.positive_lower s) (fun s ↦ C.positive_upper s)
  have hwm : C.windowSquare = Q.comp (squareLengthReparam rW) := by
    apply ContinuousMap.ext
    intro q
    change C.window (q.1,q.2) = _
    rw [hwindow,actualSewnWindow_readback W hclock u L hLower]
    rfl
  have hw := signedSquareClass_congr
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U)
    false true hwm (fun s ↦ C.window_lower s) (fun s ↦ C.window_upper s)
    (fun s ↦ actualSewnWholeSquare_lower_mem W hclock u L hLower (rW s))
    (fun s ↦ actualSewnWholeSquare_upper_mem W hclock u L U hLower hUpper (rW s))
  unfold NativeContinuationEndpointChain.SmoothCappedWindow.polygonClass
  rw [hn,hw,hp]
  exact signedSquareClass_three_restrictions
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) false true Q
    (actualSewnWholeSquare_lower_mem W hclock u L hLower)
    (actualSewnWholeSquare_upper_mem W hclock u L U hLower hUpper)
    rN rW rP (stripParameter a) (stripParameter b)
    (negativeTailCoordinate_zero _) (negativeTailCoordinate_one _)
    (physicalWindowCoordinate_zero a b) (physicalWindowCoordinate_one a b)
    (positiveTailCoordinate_zero _) (positiveTailCoordinate_one _)

end JainFirst.Unconditional.ContinuationCollaredClass
