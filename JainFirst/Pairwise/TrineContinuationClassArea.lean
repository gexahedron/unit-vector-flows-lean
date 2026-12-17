module

public import JainFirst.Pairwise.ContinuationNativeClassArea
public import JainFirst.Pairwise.TrineNativeClassArea
public import JainFirst.Pairwise.TrineNativeEnergyIdentity
import all JainFirst.Pairwise.TrineNativeClassArea
import all JainFirst.StripCompactnessMonotonePeriods

/-!
# Labelled area of actual trine continuation strips

The literal trine and equator labels provide the smooth Lagrangian embeddings
and the centred symplectic endpoint charts. A fixed-Hamiltonian continuation
with cylindrical almost-complex ends therefore has class area equal to its
actual energy minus the Hamiltonian endpoint difference. No area-limit or
capping-class assertion is an assumption.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem continuation_trineProductForm_closed : mextDeriv trineProductForm.val = 0 :=
  (SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed

/-- The area of the actual trine continuation class includes exactly the
fixed-Hamiltonian endpoint correction. The native output is the negative end;
the native input is the positive end. -/
theorem trineNativeClassArea_eq_continuation_energy_sub_hamiltonian
    {D : ContinuationData trineProductForm} {K : ℝ → TrineProduct → ℝ}
    {input output : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    (DMinus DPlus : StripData trineProductForm)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus) :
    trineNativeClassArea u.polygonClass =
      u.energy - (continuationEndIntegral K input - continuationEndIntegral K output) := by
  let := trineLabelCharts
  have := trineLabel_isManifold
  have := trineLabel_sigmaCompact
  have hxMinus : xMinus ∈ globalTrine ∩ globalEquators := by
    constructor
    · simpa only [u.atOutput, hendMinus] using u.atLower chordStart
    · simpa only [u.atOutput, hendMinus] using u.atUpper chordStart
  have hxPlus : xPlus ∈ globalTrine ∩ globalEquators := by
    constructor
    · simpa only [u.atInput, hendPlus] using u.atLower chordFinish
    · simpa only [u.atInput, hendPlus] using u.atUpper chordFinish
  obtain ⟨ψMinus, hsMinus, hzeroMinus, hMinus₀, hMinus₁, hfMinus⟩ := exists_trineEndpointChart hxMinus
  obtain ⟨ψPlus, hsPlus, hzeroPlus, hPlus₀, hPlus₁, hfPlus⟩ := exists_trineEndpointChart hxPlus
  unfold trineNativeClassArea nativeClassArea
  exact u.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian
    isSymplectic_trineProductForm.isNondegenerate hH DMinus DPlus hdataMinus hdataPlus
    continuation_trineProductForm_closed trineLabel_isSmoothEmbedding trineLabel_mpullback_eq_zero
    ψMinus ψPlus hsMinus hsPlus hzeroMinus hzeroPlus hendMinus hendPlus
    hMinus₀ hMinus₁ hPlus₀ hPlus₁ hfMinus hfPlus

/-- In the convention `ι_X ω = -dK`, the native Hamiltonian is `-K`.
The energy is actual class area plus the negative-end action minus the
positive-end action. -/
theorem trineContinuation_energy_eq_classArea_negativeHamiltonianConvention
    {D : ContinuationData trineProductForm} {K : ℝ → TrineProduct → ℝ}
    {input output : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = -K z.2 x)
    (DMinus DPlus : StripData trineProductForm)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus) :
    u.energy = trineNativeClassArea u.polygonClass +
      continuationEndIntegral K output - continuationEndIntegral K input := by
  have h := trineNativeClassArea_eq_continuation_energy_sub_hamiltonian
    (K := fun t x ↦ -K t x) u hH DMinus DPlus hdataMinus hdataPlus hendMinus hendPlus
  simp only [continuationEndIntegral, intervalIntegral.integral_neg] at h ⊢
  linarith

/-- The literal endpoint integral at a canonical trine endpoint. -/
theorem continuationEndIntegral_globalArcEndPoint (ε : ℝ) (other endpoint : Bool) :
    continuationEndIntegral (fun _ x ↦ globalHamiltonian ε x)
      (ContinuousMap.const ChordInterval (globalArcEndPoint other endpoint)) =
        if endpoint then ε else -ε := by
  simp [continuationEndIntegral, globalHamiltonian_globalArcEndPoint]

/-- For every ordered pair of the four canonical endpoints, the actual
continuation class has the explicit native Hamiltonian correction. -/
theorem prescribedContinuation_classArea
    {D : ContinuationData trineProductForm} (ε : ℝ)
    (hH : ∀ z x, D.hamiltonian (z, x) = globalHamiltonian ε x)
    (DMinus DPlus : StripData trineProductForm)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    (otherIn endpointIn otherOut endpointOut : Bool)
    (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators)
      (ContinuousMap.const ChordInterval (globalArcEndPoint otherIn endpointIn))
      (ContinuousMap.const ChordInterval (globalArcEndPoint otherOut endpointOut))) :
    trineNativeClassArea u.polygonClass =
      u.energy - ((if endpointIn then ε else -ε) - (if endpointOut then ε else -ε)) := by
  simpa only [continuationEndIntegral_globalArcEndPoint] using
    trineNativeClassArea_eq_continuation_energy_sub_hamiltonian
      (K := fun _ x ↦ globalHamiltonian ε x) u hH
      DMinus DPlus hdataMinus hdataPlus (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Comparing an actual continuation trajectory with an ordinary reference
strip leaves precisely the area of their integral class difference. This is
the geometric input for a subsequent topological index--area comparison. -/
theorem trineContinuation_energy_sub_eq_referenceClassArea
    {D : ContinuationData trineProductForm} {D₀ : StripData trineProductForm}
    {K : ℝ → TrineProduct → ℝ}
    {input output : HamiltonianChord D₀ globalTrine globalEquators}
    (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators)
      input.val output.val)
    (v : Strip D₀ input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    (hH₀ : ∀ t x, D₀.hamiltonian (t, x) = K t x)
    (DMinus DPlus : StripData trineProductForm)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    u.energy - v.energy = trineNativeClassArea (u.polygonClass - v.polygonClass) := by
  have hInt (x : HamiltonianChord D₀ globalTrine globalEquators) :
      continuationEndIntegral K x.val = x.hamiltonianIntegral := by
    simp only [continuationEndIntegral, HamiltonianChord.hamiltonianIntegral, hH₀,
      intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [map_sub,
    trineNativeClassArea_eq_continuation_energy_sub_hamiltonian u hH
      DMinus DPlus hdataMinus hdataPlus hendMinus hendPlus,
    trineNativeClassArea_eq_energy_sub_hamiltonian v hendMinus hendPlus,
    hInt input, hInt output]
  ring

end JainFirst.Pairwise.TrineAmbient
