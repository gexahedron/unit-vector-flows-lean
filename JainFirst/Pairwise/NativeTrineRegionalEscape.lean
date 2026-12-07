module

public import JainFirst.Pairwise.NativeTrineRegionalSeparation
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient

/-!
# Compact escape of arbitrary small regional trine zeros

The two original nonstationary components retain fixed positive physical
separations while their centres diverge in opposite directions. Actual
open neighborhoods in the original native translation quotient therefore
avoid all sufficiently long regional zeros under a common vanishing norm
envelope. A finite subcover gives escape from every compact subset.

The supplied regional zero, original datum, full chords, geometric branch
and weight remain fixed. No old inverse bound, chosen correction family,
class or energy identity, Fredholm index, neck continuity or completed-zero
quotient is an input. Every native recovery is compared by its literal
compactified map; the direct recovery corollary constructs nonstationarity
from the same physical separation.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ
local notation "Q" => StripModuli input output
local notation "N" => Subtype (fun g : Strip D input output ↦ Strip.Nonstationary g)

/-- Both component witnesses give one positive distance from every
fixed compactified map, uniformly under arbitrary physical translations
of every admissible regional zero at a sufficiently long neck. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_shift_separation
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    ∃ ε > (0 : ℝ), ∀ u : C(Square, P),
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ → ∀ a : ℝ,
        ε ≤ dist (compactStripShift a C.physicalMap) u := by
  obtain ⟨s₀, s₁, r₀, r₁, t₀, t₁, c, hc, hBoth⟩ :=
    I.exists_eventually_regionalZero_physicalMap_two_separations hδ hBound
  refine ⟨c / 4, div_pos hc (by norm_num), ?_⟩
  intro u
  obtain ⟨T, hT⟩ := exists_long_neck_dist_compactStripShift_ge u s₀ s₁ r₀ r₁ t₀ t₁ hc
  filter_upwards [hBoth, eventually_ge_atTop T] with ℓ hℓ hTℓ C hNorm a
  exact hT ℓ hTℓ C.physicalMap (hℓ C hNorm).1 (hℓ C hNorm).2 a

/-- Every unbroken native quotient point has an actual open neighborhood
avoiding all exact native recoveries of sufficiently long regional zeros.
Only the regional state's own vanishing norm bound is required. -/
theorem TrineHeightGluingInverseFamily.exists_open_eventually_regionalZero_recovery_avoids
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) (q : Q) :
    ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
        ∀ g : Strip D input output, g.map = C.physicalMap →
          ∀ hn : g.Nonstationary, stripPoint D input output ⟨g, hn⟩ ∉ V := by
  obtain ⟨s₀, s₁, r₀, r₁, t₀, t₁, c, hc, hBoth⟩ :=
    I.exists_eventually_regionalZero_physicalMap_two_separations hδ hBound
  obtain ⟨V, hV, hq, T, hT⟩ := exists_open_stripModuli_avoiding_two_separations
    D input output s₀ s₁ r₀ r₁ t₀ t₁ hc q
  refine ⟨V, hV, hq, ?_⟩
  filter_upwards [hBoth, eventually_ge_atTop T] with ℓ hℓ hTℓ C hNorm g hg hn
  apply hT ℓ hTℓ ⟨g, hn⟩
  · simpa only [hg] using (hℓ C hNorm).1
  · simpa only [hg] using (hℓ C hNorm).2

/-- All sufficiently long admissible regional zeros escape every compact
subset of the original native quotient under every literal native recovery.
This uses compactness only for the prescribed subset of that quotient. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_outside_compact
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {K : Set Q} (hK : IsCompact K) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      ∀ g : Strip D input output, g.map = C.physicalMap →
        ∀ hn : g.Nonstationary, stripPoint D input output ⟨g, hn⟩ ∉ K := by
  classical
  choose V hOpen hMem hAvoid using
    fun q : Q ↦ I.exists_open_eventually_regionalZero_recovery_avoids hδ hBound q
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hOpen
    (fun q _ ↦ mem_iUnion.mpr ⟨q, hMem q⟩)
  have hAll := s.eventually_all.2 (fun q _ ↦ hAvoid q)
  filter_upwards [hAll] with ℓ hℓ C hNorm g hg hn hInside
  obtain ⟨q, hq, hqV⟩ := mem_iUnion₂.mp (hs hInside)
  exact hℓ q hq C hNorm g hg hn hqV

/-- The native strip constructed from the same regional zero is eventually
nonstationary and its actual quotient point avoids the prescribed compact
set. No supplied native recovery or nonstationarity premise is required. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_nativeStrip_outside_compact
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {K : Set Q} (hK : IsCompact K) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      ∃ hn : (C.nativeStrip hδ).Nonstationary,
        stripPoint D input output ⟨C.nativeStrip hδ, hn⟩ ∉ K := by
  filter_upwards [I.eventually_regionalZero_nativeStrip_nonstationary hδ hBound,
    I.eventually_regionalZero_recovery_outside_compact hδ.le hBound hK]
    with ℓ hN hAway C hNorm
  exact ⟨hN C hNorm, hAway C hNorm (C.nativeStrip hδ) rfl (hN C hNorm)⟩

/-- Along every cofinal indexing filter, the original quotient points of
the supplied regional zeros' exact recoveries converge to the cocompact
filter. No continuity of the supplied zeros or recoveries is assumed. -/
theorem TrineHeightGluingInverseFamily.tendsto_cocompact_regionalZero_recovery
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Regional (length i)) (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i))
    (g : ι → N) (hg : ∀ i, (g i).val.map = (C i).physicalMap) :
    Tendsto (fun i ↦ stripPoint D input output (g i)) p (cocompact Q) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  filter_upwards [hLength.eventually
    (I.eventually_regionalZero_recovery_outside_compact hδ hBound hK)] with i hi
  exact hi (C i) (hNorm i) (g i).val (hg i) (g i).property

/-- No nontrivial diverging-neck family of these same regional recoveries
can converge to an unbroken native quotient point. The constructed open
neighborhoods give the conclusion without a Hausdorff quotient assumption. -/
theorem TrineHeightGluingInverseFamily.not_tendsto_regionalZero_recovery_unbroken
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} [p.NeBot]
    (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Regional (length i)) (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i))
    (g : ι → N) (hg : ∀ i, (g i).val.map = (C i).physicalMap) (q : Q) :
    ¬ Tendsto (fun i ↦ stripPoint D input output (g i)) p (𝓝 q) := by
  obtain ⟨V, hV, hq, hAvoid⟩ :=
    I.exists_open_eventually_regionalZero_recovery_avoids hδ hBound q
  intro hlim
  have hNot : ∀ᶠ i in p, stripPoint D input output (g i) ∉ V := by
    filter_upwards [hLength.eventually hAvoid] with i hi
    exact hi (C i) (hNorm i) (g i).val (hg i) (g i).property
  have hIn := hlim.eventually (hV.mem_nhds hq)
  obtain ⟨i, hi, hni⟩ := (hIn.and hNot).exists
  exact hni hi

end JainFirst.Pairwise.TrineAmbient
