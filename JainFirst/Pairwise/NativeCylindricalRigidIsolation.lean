module

public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedQuotient
public import JainFirst.Native.StripAnalysis.SliceIndex
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all Mathlib.Basic.Real.Basic

/-!
# Isolation of the actual cylindrical index-one quotient

The carrier-wide physical section selection supplies the same end rate for
all strips with the original ordered ends. Its regular weighted derivative,
physical translation vector and actual weighted inverse give a local phase
chart in the original native quotient. At full index one, restricting the
same derivative to that normalized phase removes its entire kernel, so the
native quotient point is isolated.

The original datum, positive weight, selected frame, tube, full chord paths
and quotient topology are retained. The bound `η ≤ r` is the bound exported
by the original uniform-family selector; no smaller weight is selected.
No compactness, finite count, native quotient atlas or isolation premise
is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 GraphTrace NativeInterface.V2 Unconditional.CrossBlock

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Restriction to a phase normalized on the actual kernel direction
isolates the zero of an onto Fredholm section of full index one. -/
private theorem normalizedSlice_zero_isolated
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : W → Y) (L : W →L[ℝ] Y) (slice : W →L[ℝ] ℝ) (orbit : W)
    (hf : HasFDerivAt f L 0) (hf₀ : f 0 = 0)
    (hFred : L.IsFredholm) (hSurj : Surjective L) (hOne : L.index = 1)
    (hNorm : slice orbit = 1) (hKernel : L orbit = 0) :
    IsOpen ({⟨0, hf₀⟩} : Set {x : slice.ker // f x.val = 0}) := by
  let : CompleteSpace slice.ker := slice.isClosed_ker.completeSpace_coe
  obtain ⟨hSlice, hOnto⟩ :=
    JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
      L slice orbit hNorm hKernel hFred
  obtain ⟨_, _, _, _, hSFred, hSIndex, _⟩ := hSlice
  let A : slice.ker →L[ℝ] Y := L.comp slice.ker.subtypeL
  have hFD : HasFDerivAt (fun x : slice.ker ↦ f x.val) A 0 :=
    hf.comp 0 slice.ker.subtypeL.hasFDerivAt
  have hZero : A.index = 0 := by
    rw [hSIndex, hOne]
    norm_num
  have hAcc : ¬ AccPt (0 : slice.ker) (𝓟 {x : slice.ker | f x.val = 0}) :=
    not_accPt_levelSet_of_index_eq_zero hFD
      (LinearMap.range_eq_top.mpr (hOnto hSurj)) hSFred.finite_ker hZero
  apply (isOpen_singleton_iff_punctured_nhds _).mpr
  apply (nhds_ne_subtype_eq_bot_iff
    (S := {x : slice.ker | f x.val = 0}) (x := ⟨0, hf₀⟩)).mpr
  exact not_neBot.mp hAcc

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance cylindricalRigidIsolationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁}

include selection in
/-- The selected common-rate profiles give the actual same-ended readout
needed by the weighted native inverse. The endpoint point is read from the
original full chord, and the same rate `r` is used for every strip. -/
theorem selected_endReadoutJets
    (v : Strip A input output) (b : Bool) :
    CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map)
      (if b then output.val stripTransportMidpoint else input.val stripTransportMidpoint) b r := by
  let F := family D j₀ j₁ hRange₀ hRange₁ selection v
  cases b
  · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, v.atInput, F.profile_rate]
      using F.profile.readout true
  · simpa only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, v.atOutput, F.profile_rate]
      using F.profile.readout false

/-- Every nonstationary full-index-one strip that is regular at the
retained weight is isolated in the literal original translation quotient.
The derivative and physical translation vector belong to the same
selected section; neither a smooth quotient atlas nor zero recovery is
an extra hypothesis. -/
theorem selected_indexOne_isolated
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η)
    (u : Strip A input output) (hn : u.Nonstationary)
    (hReg : LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u)
    (hOne : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1) :
    IsOpen ({stripPoint A input output ⟨u,hn⟩} : Set (Floer.StripModuli input output)) := by
  let U := family D j₀ j₁ hRange₀ hRange₁ selection u
  obtain ⟨C,hC,hOnto⟩ := hReg
  obtain ⟨orbit,_,hRaw,hNe,_,hReal,_⟩ := hC.physicalSlice hn
  have hKernel : C.linearization orbit = 0 := hReal.2.1
  have hOneC : C.linearization.index = 1 := hC.index_eq_reference.trans hOne
  let endPoint (b : Bool) :=
    if b then output.val stripTransportMidpoint else input.val stripTransportMidpoint
  have hEnds (v : Strip A input output) (b : Bool) :
      CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map) (endPoint b) b r :=
    selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection v b
  obtain ⟨Q,V,O,_,huV,hO,_,hb₀,H,hH⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedQuotient u U.frame hZero hRange₀ hRange₁
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      hδ.le (hδη.trans_le hηr) C hC.fredholm endPoint hEnds hn orbit hNe hRaw
  let State := StripW1p δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map U.frame.frame
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)) 4
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window V C.sectionMap Q.slice
    C.S.map (fun v : {v : Strip A input output // v.Nonstationary} ↦ v.val.map)
  let b₀ : B := ⟨0,hb₀⟩
  let Z := {x : Q.slice.ker // C.sectionMap x.val = 0}
  let z₀ : Z := ⟨0,hC.section_zero⟩
  let read (b : B) : Z := ⟨⟨b.val,b.property.2.2.1⟩,b.property.2.1⟩
  have hRead : Continuous read :=
    (continuous_subtype_val.subtype_mk (fun b : B ↦ b.property.2.2.1)).subtype_mk
      (fun b : B ↦ b.property.2.1)
  have hZeroOpen : IsOpen ({z₀} : Set Z) :=
    normalizedSlice_zero_isolated C.sectionMap C.linearization Q.slice orbit
      hC.derivative hC.section_zero hC.fredholm hOnto hOneC Q.slice_normalized hKernel
  have hPreimage : read ⁻¹' ({z₀} : Set Z) = ({b₀} : Set B) := by
    ext b
    constructor
    · intro hb
      apply Subtype.ext
      exact congrArg (fun z : Z ↦ z.val.val) hb
    · intro hb
      have hb' : b = b₀ := hb
      subst b
      rfl
  have hBOpen : IsOpen ({b₀} : Set B) := hPreimage ▸ hZeroOpen.preimage hRead
  have hPoint : (H b₀).val = stripPoint A input output ⟨u,hn⟩ :=
    hH b₀ ⟨u,hn⟩ huV hC.centre
  have hImage : IsOpen ((Subtype.val : O → Floer.StripModuli input output) ''
      (H '' ({b₀} : Set B))) :=
    hO.isOpenMap_subtype_val _ (H.isOpenMap _ hBOpen)
  simpa only [image_singleton,hPoint] using hImage

/-- The regularity of the one selected cylindrical datum isolates every
actual full-index-one quotient point at the very same original weight. -/
theorem allStripsRegular_indexOne_isolated
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (u : Strip A input output) (hn : u.Nonstationary)
    (hOne : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1) :
    IsOpen ({stripPoint A input output ⟨u,hn⟩} : Set (Floer.StripModuli input output)) :=
  selected_indexOne_isolated D j₀ j₁ hRange₀ hRange₁ selection hZero hηr
    hReg.1 hReg.2.1 u hn (hReg.2.2 u) hOne

end JainFirst.Pairwise.NativeCylindricalRigid
