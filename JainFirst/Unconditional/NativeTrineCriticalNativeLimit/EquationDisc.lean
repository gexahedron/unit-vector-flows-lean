module

public import JainFirst.Unconditional.DiscWindowData.ConsumerFit
public import JainFirst.Unconditional.EquationPassage.ConsumerFit
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Actual equation jets on the chosen critical-disc windows

The generic unary time-collapse theorem supplies the full native equation
clause, including every within-chart derivative of the actual one-form and
complex structure, on the same boundary-window gauges. The retained local-S
family has the required round structure on both physical boundary lines.
No target equation convergence, limit producer or profile extraction is an
input to these helpers for the constructed critical-disc limit.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}

/-- The actual unary equation converges on a disc vertex's original punctured
locus along the supplied boundary windows. The only datum identification is
the physical boundary value of its complex structure. -/
theorem equationConverges_boundaryWindow {a b : O} (hP : UnaryStripData D a b)
    (dseq : ℕ → PolygonDomain 1) (bb : ParametrizedBuilding D J)
    (v : Fin (bb.val.edges + 1)) {l : O} {d : HolomorphicDisc I (L l) (J l)}
    (hdisc : bb.val.component v = .disc l d) (hflag : (1 : ℂ) ∈ nodeFlags bb v)
    (σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hfreeze : ∀ y, (D.pairData a b).complexStructure.tangentEndomorphism (t₀, y) =
      (J l).toEndomorphism y) :
    EquationConverges (I := I)
      (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (dseq m)))
      (fun m w ↦ ((D.polygonData 1 ![a, b] (dseq m)).complexStructure w).toEndomorphism)
      ((bb.val.component v).oneForm D J)
      (fun w ↦ (bb.val.component v).structure D J (w : OnePoint ℂ))
      (fun m ↦ boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m))
      (smoothBuildingLocus D J bb v) := by
  have hsrc : (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (dseq m))) =
      fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (D.pairData a b) (dseq m)) := by
    funext m
    rw [hP]
  have hsrcJ : (fun m (w : ℂ) (y : M) ↦
      ((D.polygonData 1 ![a, b] (dseq m)).complexStructure w).toEndomorphism y) =
      fun m w y ↦ ((UnaryStrip.polygonData (D.pairData a b) (dseq m)).complexStructure
        w).toEndomorphism y := by
    funext m w y
    rw [hP]
  have htgt : (bb.val.component v).oneForm D J = fun _ _ _ ↦ 0 := by
    rw [hdisc]
    rfl
  have htgtJ : (fun w : ℂ ↦ (bb.val.component v).structure D J (w : OnePoint ℂ)) =
      fun _ y ↦ (D.pairData a b).complexStructure.tangentEndomorphism (t₀, y) := by
    rw [hdisc]
    funext w y
    change (J l).toEndomorphism y = _
    exact (hfreeze y).symm
  rw [hsrc, hsrcJ, htgt, htgtJ]
  exact discWindowDataConverges (D.pairData a b) dseq _ _ t₀
    (uniqueDiffOn_smoothBuildingLocus_disc hdisc)
    (boundaryWindowsCollapse dseq σ ε t₀ _ ht₀ hε hε0
      (smoothBuildingLocus_disc_subset hdisc hflag)
      (uniqueDiffOn_smoothBuildingLocus_disc hdisc))

end General

section Trine

open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

variable {εF : ℝ} (F : TrineKleinHilbertHeightFamily εF)
  (aL : JainFirst.Analysis.HilbertParameters)

local notation "Dₜ" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Jₜ" => NativeRetainedUnaryGeometry.Trine.boundaryStructure

/-- The original local-S native geometry satisfies the equation clause on
both physical sides, using the same actual source domains, centres and scales.
The round boundary identity is a field of the unchanged original family. -/
theorem trine_equationConverges_boundaryWindow
    {input output : (Dₜ).Generators false true}
    (u : ℕ → (Dₜ).Configurations ![false, true] (unaryInputs Dₜ false true input) output)
    (bb : ParametrizedBuilding Dₜ Jₜ) (v : Fin (bb.val.edges + 1))
    {l : Bool} {d : HolomorphicDisc triangleModel
      (stripLabels globalTrine globalEquators l) (Jₜ l)}
    (hdisc : bb.val.component v = .disc l d) (hflag : (1 : ℂ) ∈ nodeFlags bb v)
    (σ ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    EquationConverges (I := triangleModel)
      (fun m ↦ NativeInterface.oneForm ((Dₜ).polygonData 1 ![false, true] (u m).val.1))
      (fun m w ↦ (((Dₜ).polygonData 1 ![false, true] (u m).val.1).complexStructure w).toEndomorphism)
      ((bb.val.component v).oneForm Dₜ Jₜ)
      (fun w ↦ (bb.val.component v).structure Dₜ Jₜ (w : OnePoint ℂ))
      (fun m ↦ boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m))
      (smoothBuildingLocus Dₜ Jₜ bb v) := by
  have hP : UnaryStripData Dₜ false true :=
    EquationPassage.unaryStripData_of_actualMarkedData Dₜ
      (NativeRetainedUnaryGeometry.Trine.markedStripData F aL false true)
  have hfreeze (y : TrineProduct) :
      ((Dₜ).pairData false true).complexStructure.tangentEndomorphism (t₀, y) =
        (Jₜ l).toEndomorphism y := by
    change (F.data aL).complexStructure.tangentEndomorphism (t₀, y) =
      triangleProductStructure.toEndomorphism y
    rcases ht₀ with rfl | rfl
    · exact F.roundBoundary aL false y
    · exact F.roundBoundary aL true y
  exact equationConverges_boundaryWindow hP (fun m ↦ (u m).val.1) bb v hdisc hflag
    σ ε hε hε0 ht₀ hfreeze

end Trine

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
