module

public import JainFirst.Pairwise.NativeTrineRegionalFamilyUniform
public import JainFirst.Pairwise.NativeTrineRegionalFamilyNonstationary
public import JainFirst.Pairwise.NativeTrineRegionalFamilyEnergy
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily

/-!
# Regional-zero consequences on the complete original broken carrier

A supplied family retains one original geometric branch for every original
broken pair and one regional zero at every neck on its common ray. Its norm
has a common envelope tending to zero. No equality with the old pointwise
Newton family, and no continuity or slice construction, is required.

Every zero has its literal native recovery. Finiteness of the complete
carrier gives one later threshold for nonstationarity and for each prescribed
family of compact-window jet estimates. The same zeros are used throughout.
Exact energy addition is derived only after the original class identity is
supplied by the separate class-conservation argument.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Only the original branch geometry is retained; the zero is not
required to come from the old Newton inverse or its numerical bounds. -/
structure TrineRegionalBranchData {D : StripData trineProductForm}
    (δ : ℝ) (b : TrineHeightBrokenConfigurations D) where
  left : TrineHeightIsolatedGluingData b.2.2.2.1 δ
  right : TrineHeightIsolatedGluingData b.2.2.2.2 δ
  splice : TrineHeightIsolatedPairSplice left right
  inverse : TrineHeightGluingInverseFamily left right splice.chart splice.planes

/-- A general supplied zero family, on every original broken pair.
Coherence and phase-slice data can be forgotten into this interface once
constructed; this structure does not assert their existence. -/
structure TrineRegionalFamilyData (D : StripData trineProductForm) (δ : ℝ) where
  branches : ∀ b : TrineHeightBrokenConfigurations D, TrineRegionalBranchData δ b
  neck : ℝ
  bound : ℝ → ℝ
  bound_tendsto_zero : Tendsto bound atTop (𝓝 0)
  zeros : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    TrineRegionalZeroData (branches b).left (branches b).right
      (branches b).splice.chart (branches b).splice.planes (branches b).inverse ℓ
  norm_le : ∀ b ℓ (hℓ : neck ≤ ℓ), ‖(zeros b ℓ hℓ).correction‖ ≤ bound ℓ

variable {D : StripData trineProductForm} {δ : ℝ}

/-- Recover the given zero at the given original neck, with no new
choice and no threshold restriction. -/
def TrineRegionalFamilyData.recoveredStrip (A : TrineRegionalFamilyData D δ)
    (hδ : 0 < δ) (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    Strip D b.1 b.2.1 :=
  (A.zeros b ℓ hℓ).nativeStrip hδ

/-- Literal equality on the entire compactified square. -/
@[simp] theorem TrineRegionalFamilyData.recoveredStrip_map
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (hℓ : A.neck ≤ ℓ) :
    (A.recoveredStrip hδ b ℓ hℓ).map = (A.zeros b ℓ hℓ).physicalMap := rfl

/-- Finiteness supplies one later neck for all original broken pairs.
Only the threshold changes; all supplied zeros and recoveries stay fixed. -/
theorem TrineRegionalFamilyData.exists_nonstationaryNeck
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ) :
    ∃ N : ℝ, ∃ hN : A.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).Nonstationary := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_regionalZero_nativeStrip_nonstationary
      hδ A.bound_tendsto_zero
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  refine ⟨max A.neck T, le_max_left _ _, ?_⟩
  intro b ℓ hℓ
  exact hT ℓ ((le_max_right _ _).trans hℓ) b
    (A.zeros b ℓ ((le_max_left _ _).trans hℓ))
    (A.norm_le b ℓ ((le_max_left _ _).trans hℓ))

/-- The native quotient point of the same recovery whenever its
nonstationarity has been proved. -/
def TrineRegionalFamilyData.quotient (A : TrineRegionalFamilyData D δ)
    (hδ : 0 < δ) (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (hℓ : A.neck ≤ ℓ) (hn : (A.recoveredStrip hδ b ℓ hℓ).Nonstationary) :
    StripModuli b.1 b.2.1 :=
  stripPoint D b.1 b.2.1 ⟨A.recoveredStrip hδ b ℓ hℓ, hn⟩

/-- Every supplied branch has the original full physical jet limits
along every cofinal filter, for the same zeros on its retained ray. -/
theorem TrineRegionalFamilyData.physicalJets
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, A.neck ≤ length i) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap (A.branches b).left.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x
            (stripMap (A.recoveredStrip hδ b (length i) (hNeck i)).map
              (z.1 - length i, z.2))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k
          (extChartAt I₃ x ∘ stripMap (A.branches b).left.representative.map)
          Floer.closedStrip) p S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap (A.branches b).right.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x
            (stripMap (A.recoveredStrip hδ b (length i) (hNeck i)).map
              (z.1 + length i, z.2))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k
          (extChartAt I₃ x ∘ stripMap (A.branches b).right.representative.map)
          Floer.closedStrip) p S) := by
  exact (A.branches b).inverse.tendstoUniformlyOn_shifted_regionalZero_jets_filter
    hδ A.bound_tendsto_zero length hLength
    (fun i ↦ A.zeros b (length i) (hNeck i))
    (fun i ↦ A.norm_le b (length i) (hNeck i))

/-- One later neck controls all prescribed left and right compact jet
windows over the complete finite carrier. Charts, windows, derivative
orders and tolerances may differ between branches and between sides. -/
theorem TrineRegionalFamilyData.exists_uniformJetNeck
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ)
    (xL xR : TrineHeightBrokenConfigurations D → TrineProduct)
    (SL SR : TrineHeightBrokenConfigurations D → Set Point)
    (hSL : ∀ b, IsCompact (SL b)) (hSR : ∀ b, IsCompact (SR b))
    (hSubL : ∀ b, SL b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).left.representative.map) ⁻¹' (extChartAt I₃ (xL b)).source)
    (hSubR : ∀ b, SR b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).right.representative.map) ⁻¹' (extChartAt I₃ (xR b)).source)
    (kL kR : TrineHeightBrokenConfigurations D → ℕ)
    (εL εR : TrineHeightBrokenConfigurations D → ℝ)
    (hεL : ∀ b, 0 < εL b) (hεR : ∀ b, 0 < εR b) :
    ∃ N : ℝ, ∃ hN : A.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (∀ z ∈ SL b, dist
        (iteratedFDerivWithin ℝ (kL b)
          (fun w : Point ↦ extChartAt I₃ (xL b)
            (stripMap (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).map (w.1 - ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kL b)
          (extChartAt I₃ (xL b) ∘ stripMap (A.branches b).left.representative.map)
          Floer.closedStrip z) < εL b) ∧
      (∀ z ∈ SR b, dist
        (iteratedFDerivWithin ℝ (kR b)
          (fun w : Point ↦ extChartAt I₃ (xR b)
            (stripMap (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).map (w.1 + ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kR b)
          (extChartAt I₃ (xR b) ∘ stripMap (A.branches b).right.representative.map)
          Floer.closedStrip z) < εR b) := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (((A.branches b).inverse.eventually_regionalZero_shifted_jets
      hδ A.bound_tendsto_zero).1 (xL b) (SL b) (hSL b) (hSubL b) (kL b) (εL b) (hεL b)).and
      (((A.branches b).inverse.eventually_regionalZero_shifted_jets
        hδ A.bound_tendsto_zero).2 (xR b) (SR b) (hSR b) (hSubR b) (kR b) (εR b) (hεR b))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  refine ⟨max A.neck T, le_max_left _ _, ?_⟩
  intro b ℓ hℓ
  have hBoth := hT ℓ ((le_max_right _ _).trans hℓ) b
  exact ⟨hBoth.1 (A.zeros b ℓ ((le_max_left _ _).trans hℓ))
      (A.norm_le b ℓ ((le_max_left _ _).trans hℓ)),
    hBoth.2 (A.zeros b ℓ ((le_max_left _ _).trans hℓ))
      (A.norm_le b ℓ ((le_max_left _ _).trans hℓ))⟩

/-- Eventual class addition on each original branch supplies one common
later neck for exact original energy addition. The class theorem is an
explicit input, and the same supplied zeros are used at that later neck. -/
theorem TrineRegionalFamilyData.exists_energyNeck_of_class
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hClass : ∀ b, ∀ᶠ ℓ : ℝ in atTop, ∀ hℓ : A.neck ≤ ℓ,
      (A.recoveredStrip hδ b ℓ hℓ).polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass) :
    ∃ N : ℝ, ∃ hN : A.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).energy =
        b.2.2.2.1.val.energy + b.2.2.2.2.val.energy := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hClass)
  refine ⟨max A.neck T, le_max_left _ _, ?_⟩
  intro b ℓ hℓ
  exact (A.zeros b ℓ ((le_max_left _ _).trans hℓ)).energy_eq_add_of_class
    hδ ε hε hπ hH
    (hT ℓ ((le_max_right _ _).trans hℓ) b ((le_max_left _ _).trans hℓ))

end JainFirst.Pairwise.TrineAmbient
