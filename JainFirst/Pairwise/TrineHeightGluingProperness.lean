module

public import JainFirst.Pairwise.TrineHeightGluingSeparation
public import JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient

/-!
# Long-neck gluing leaves every compact set of unbroken native strips

The two actual nonstationary component witnesses force all sufficiently
long corrections away from each fixed compactified map, uniformly under
arbitrary translations. Open images under the original quotient map give
neighborhoods of every unbroken quotient point avoiding these corrections.
A finite subcover proves escape from every compact subset of that native
quotient. Every exact smooth recovery inherits these conclusions.

This is the escape property required of a gluing end. It does not assert
existence of smooth recovery, continuity in neck length, injectivity,
coverage or a collar parametrization.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ
local notation "Q" => StripModuli input output
local notation "N" => Subtype (fun g : Strip D input output ↦ Strip.Nonstationary g)

/-- One positive distance, supplied by the two original components,
separates all translates of sufficiently long physical corrections from
any prescribed compactified map. The threshold may depend on that map. -/
theorem TrineHeightGluingInverseFamily.exists_eventually_physicalMap_shift_separation
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∃ ε > (0 : ℝ), ∀ u : C(Square,P),
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ, ∀ a : ℝ,
        ε ≤ dist (compactStripShift a C.physicalMap) u := by
  obtain ⟨s₀,s₁,r₀,r₁,t₀,t₁,c,hc,hBoth⟩ :=
    I.exists_eventually_physicalMap_two_separations hδ hRate (K := K) (ρ := ρ)
  refine ⟨c/4,div_pos hc (by norm_num),?_⟩
  intro u
  obtain ⟨T,hT⟩ := exists_long_neck_dist_compactStripShift_ge u s₀ s₁ r₀ r₁ t₀ t₁ hc
  filter_upwards [hBoth,eventually_ge_atTop T] with ℓ hℓ hTℓ C a
  exact hT ℓ hTℓ C.physicalMap (hℓ C).1 (hℓ C).2 a

/-- Every unbroken native class has an actual open neighborhood missing
all exact native recoveries of sufficiently long correction packets. -/
theorem TrineHeightGluingInverseFamily.exists_open_eventually_recovery_avoids
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) (q : Q) :
    ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        ∀ (g : Strip D input output), g.map = C.physicalMap →
          ∀ hn : g.Nonstationary, stripPoint D input output ⟨g,hn⟩ ∉ V := by
  obtain ⟨s₀,s₁,r₀,r₁,t₀,t₁,c,hc,hBoth⟩ :=
    I.exists_eventually_physicalMap_two_separations hδ hRate (K := K) (ρ := ρ)
  obtain ⟨V,hV,hq,T,hT⟩ := exists_open_stripModuli_avoiding_two_separations
    D input output s₀ s₁ r₀ r₁ t₀ t₁ hc q
  refine ⟨V,hV,hq,?_⟩
  filter_upwards [hBoth,eventually_ge_atTop T] with ℓ hℓ hTℓ C g hg hn
  apply hT ℓ hTℓ ⟨g,hn⟩
  · simpa only [hg] using (hℓ C).1
  · simpa only [hg] using (hℓ C).2

/-- Every compact subset of the original native translation quotient
is avoided uniformly over all sufficiently long-neck correction packets
and all exact recoveries. No compactness or topology of a completed-zero
quotient is substituted for the native quotient. -/
theorem TrineHeightGluingInverseFamily.eventually_recovery_outside_compact
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {S : Set Q} (hS : IsCompact S) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
      ∀ (g : Strip D input output), g.map = C.physicalMap →
        ∀ hn : g.Nonstationary, stripPoint D input output ⟨g,hn⟩ ∉ S := by
  classical
  choose V hOpen hMem hAvoid using
    fun q : Q ↦ I.exists_open_eventually_recovery_avoids hδ hRate (K := K) (ρ := ρ) q
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover V hOpen
    (fun q _ ↦ mem_iUnion.mpr ⟨q,hMem q⟩)
  have hAll := s.eventually_all.2 (fun q _ ↦ hAvoid q)
  filter_upwards [hAll] with ℓ hℓ C g hg hn hInside
  obtain ⟨q,hq,hqV⟩ := mem_iUnion₂.mp (hs hInside)
  exact hℓ q hq C g hg hn hqV

/-- For arbitrary indexing filters and exact recovered native
representatives, necks tending to infinity escape every compact subset
of the actual unbroken quotient. Continuity of the chosen packets or
recoveries is not required for this filter statement. -/
theorem TrineHeightGluingInverseFamily.tendsto_cocompact_recovery
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i)) (g : ι → N)
    (hg : ∀ i, (g i).val.map = (C i).physicalMap) :
    Tendsto (fun i ↦ stripPoint D input output (g i)) p (cocompact Q) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro S hS
  filter_upwards [hLength.eventually (I.eventually_recovery_outside_compact hδ hRate hS)]
    with i hi
  exact hi (C i) (g i).val (hg i) (g i).property

/-- No sequence or nontrivial filtered family with diverging neck can
converge to an unbroken native quotient point. This uses the produced
open neighborhoods directly and needs no Hausdorff quotient assumption. -/
theorem TrineHeightGluingInverseFamily.not_tendsto_recovery_unbroken
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} [p.NeBot]
    (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i)) (g : ι → N)
    (hg : ∀ i, (g i).val.map = (C i).physicalMap) (q : Q) :
    ¬ Tendsto (fun i ↦ stripPoint D input output (g i)) p (𝓝 q) := by
  obtain ⟨V,hV,hq,hAvoid⟩ :=
    I.exists_open_eventually_recovery_avoids hδ hRate (K := K) (ρ := ρ) q
  intro hlim
  have hNot : ∀ᶠ i in p, stripPoint D input output (g i) ∉ V := by
    filter_upwards [hLength.eventually hAvoid] with i hi
    exact hi (C i) (g i).val (hg i) (g i).property
  have hIn := hlim.eventually (hV.mem_nhds hq)
  obtain ⟨i,hi,hni⟩ := (hIn.and hNot).exists
  exact hni hi

/-- If exact native recoveries exist along any nontrivial diverging-neck
family, the corresponding unbroken native quotient is noncompact. -/
theorem TrineHeightGluingInverseFamily.noncompactSpace_stripModuli_of_recovery
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} [p.NeBot]
    (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i)) (g : ι → N)
    (hg : ∀ i, (g i).val.map = (C i).physicalMap) : NoncompactSpace Q :=
  noncompactSpace_of_neBot
    (I.tendsto_cocompact_recovery hδ hRate length hLength C g hg).neBot

end JainFirst.Pairwise.TrineAmbient
