module

public import JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit
public import JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence
public import JainFirst.Unconditional.DiscNativeConvergence.Coordinates
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Disc native convergence, G: the gauge data of native convergence to a disc face

Blueprint action `collar-coverage--disc-native-convergence`.

For a native geometry `D` with the face-building inputs `hI : DiscFaceInputs D J μ`, labels `a b`, a
chord `z` and a stationary-bubble face `f` at `z`, the published building of `f` is
`faceBuildingAt hI f`, the class of `faceRef hI f`: the stationary strip at `z` filled on the canonical
unary domain, the normalized chosen representative `faceRepOut f` attached by the node flags
`(referenceFlag (faceUpper f), 1)`.

`FaceGaugeData hI f u r₀ r₁` lists the consequences of native convergence of unary configurations `u m`
to that building that the strip reading uses, for root gauges `r₀ m` and disc gauges `r₁ m`:

* `rootJets`, `discJets`: every chart derivative of the gauged maps `sol_m ∘ affineRead (r m)` converges
  within the smooth locus (`closedDisc ∩ rootOpen (faceFlag f)` at the root, `closedDisc ∩ {1}ᶜ` on the disc), the
  affine smooth clause of `ParametrizedConverges`;
* `rootLanding`, `discLanding`: compact subsets of the smooth loci eventually land in the punctured disc
  of `u m`;
* `rootSide`, `discSide`: side points (off the node flags) eventually land on sides of `u m` with the
  same label;
* `collapseRoot`, `collapseDisc`: the two halves of the node clause;
* `ends`: the external-end clause: the punctures of `u m` converge under the inverse root gauge to the
  punctures of the canonical domain, in the natural order, or the output puncture to the input one;
* `energy`: energy convergence to the area of the attached disc.

`faceGaugeData_of_fullConverges`: `FullConverges u (faceBuildingAt hI f)` gives such gauges (through the
published representative transport `obsConverges_of_fullConverges`; the equation clause is not used).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscFaceBuildings
  JainFirst.Unconditional.NativeStripConvergence
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The designated parametrized representative of the building of a face: the canonical unary domain,
the reference flag on the side of the face and the normalized chosen representative. -/
abbrev faceRef (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : ParametrizedBuilding D J :=
  faceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) (faceRepOut f)

theorem faceBuildingAt_eq_mk (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    faceBuildingAt hI f = Quotient.mk (buildingSetoid D J) (faceRef hI f) := rfl

/-- The node flag of the face on the root, `referenceFlag (faceUpper f)`. -/
abbrev faceFlag {a b : O} {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    ℂ :=
  referenceFlag (faceUpper f)

/-- The open part of the root locus: off the punctures of the canonical domain and off a flag. -/
def rootOpen (flag : ℂ) : Set ℂ :=
  (range canonicalDomain.puncture)ᶜ ∩ {flag}ᶜ

theorem isOpen_rootOpen (flag : ℂ) : IsOpen (rootOpen flag) :=
  (finite_range _).isClosed.isOpen_compl.inter isOpen_compl_singleton

/-- The limit map of the root: the filled stationary strip at `z` on the canonical domain. -/
def rootLimit (hI : DiscFaceInputs D J μ) {a b : O} (z : D.Generators a b) : ℂ → M :=
  (stationaryFill D hI.markedStripData hI.closed z canonicalDomain).solution.toFun

/-- The limit map of the disc: the normalized chosen representative of the face. -/
def discLimit {a b : O} {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    ℂ → M :=
  fun w ↦ (faceRepOut f).val.map.val w

/-- The gauged native maps `sol_m ∘ affineRead (r m)`. -/
def gauged {a b : O} {z : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z) (r : ℕ → SphereAutomorphism) :
    ℕ → ℂ → M :=
  fun m w ↦ (u m).val.2.solution.toFun (affineRead (r m) w)

/-- **The gauge data of native convergence to a disc face** used by the strip reading, for the root
limit `rootLim` with node flag `flag`, the disc limit `discLim` on the label `l` and the limit energy
`area` (for a face `f`: `rootLimit hI z`, `faceFlag f`, `discLimit f`, `(faceFibre f).1` and the area of
the attached disc, `faceGaugeData_of_fullConverges`). -/
structure FaceGaugeData {a b : O} {z : D.Generators a b}
    (rootLim : ℂ → M) (flag : ℂ) (l : O) (discLim : ℂ → M) (area : ℝ)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (r₀ r₁ : ℕ → SphereAutomorphism) : Prop where
  /-- Every chart derivative of the gauged root maps converges within the root smooth locus. -/
  rootJets : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ rootOpen flag → ∀ y : M,
    (∀ w ∈ K, rootLim w ∈ (extChartAt I y).source) → ∀ k : ℕ,
    TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ gauged u r₀ m) (closedDisc ∩ rootOpen flag))
      (iteratedFDerivWithin ℝ k (extChartAt I y ∘ rootLim) (closedDisc ∩ rootOpen flag)) atTop K
  /-- Every chart derivative of the gauged disc maps converges within the disc smooth locus. -/
  discJets : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ {1}ᶜ → ∀ y : M,
    (∀ w ∈ K, discLim w ∈ (extChartAt I y).source) → ∀ k : ℕ,
    TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ gauged u r₁ m) (closedDisc ∩ {1}ᶜ))
      (iteratedFDerivWithin ℝ k (extChartAt I y ∘ discLim) (closedDisc ∩ {1}ᶜ)) atTop K
  /-- Compact subsets of the root smooth locus eventually land in the punctured disc of `u m`. -/
  rootLanding : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ rootOpen flag →
    ∀ᶠ m in atTop, ∀ w ∈ K, r₀ m (w : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface
  /-- Compact subsets of the disc smooth locus eventually land in the punctured disc of `u m`. -/
  discLanding : ∀ K : Set ℂ, IsCompact K → K ⊆ closedDisc ∩ {1}ᶜ →
    ∀ᶠ m in atTop, ∀ w ∈ K, r₁ m (w : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface
  /-- A side point of the root off the node flag eventually lands on a side with the same label. -/
  rootSide : ∀ (j : Fin 2) (w : ℂ), w ∈ canonicalDomain.side j → w ≠ flag →
    ∀ᶠ m in atTop, ∃ j' : Fin 2,
      FloerGeometry.sideLabels ![a, b] j' = FloerGeometry.sideLabels ![a, b] j ∧
      affineRead (r₀ m) w ∈ (u m).val.1.side j'
  /-- A boundary point of the disc off `1` eventually lands on a side with the label of the face. -/
  discSide : ∀ w : ℂ, w ∈ discBoundary → w ≠ 1 →
    ∀ᶠ m in atTop, ∃ j' : Fin 2,
      FloerGeometry.sideLabels ![a, b] j' = l ∧
      affineRead (r₁ m) w ∈ (u m).val.1.side j'
  /-- The root sees the disc collapse onto the node flag. -/
  collapseRoot : Collapses (fun m w ↦ (r₀ m).symm (r₁ m w)) ((1 : ℂ) : OnePoint ℂ)
    (flag : OnePoint ℂ)
  /-- The disc sees the root collapse onto its node flag `1`. -/
  collapseDisc : Collapses (fun m w ↦ (r₁ m).symm (r₀ m w)) (flag : OnePoint ℂ)
    ((1 : ℂ) : OnePoint ℂ)
  /-- The external ends: natural, or the output puncture of `u m` goes to the input puncture. -/
  ends : (Tendsto (fun m ↦ (r₀ m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 (canonicalDomain.puncture 0 : OnePoint ℂ)) ∧
    Tendsto (fun m ↦ (r₀ m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (canonicalDomain.puncture 1 : OnePoint ℂ))) ∨
    Tendsto (fun m ↦ (r₀ m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (canonicalDomain.puncture 0 : OnePoint ℂ))
  /-- Energy convergence to the area of the attached disc. -/
  energy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
    (𝓝 area)

/-- The smooth locus of the root of the face data. -/
theorem smoothBuildingLocus_faceRef_zero (hI : DiscFaceInputs D J μ) {a b : O}
    {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    smoothBuildingLocus D J (faceRef hI f) 0 = closedDisc ∩ rootOpen (faceFlag f) := by
  have h := DiscGaugeClauses.smoothBuildingLocus_discBuilding_zero (D := D) (J := J)
    (comp := ![stationaryRoot D J hI.markedStripData hI.closed z canonicalDomain,
      .disc (faceFibre f).1 (faceRepOut f).val.map])
    (parent := fun _ ↦ 0)
    (link := fun _ ↦ .node ((faceFlag f : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (faceData_valid hI f canonicalDomain (referenceFlag_mem (faceUpper f)) (faceRepOut f)) rfl rfl
  refine h.trans (Set.ext fun w ↦ ?_)
  constructor
  · rintro ⟨⟨hw, hp⟩, hq⟩
    exact ⟨hw, hp, fun h' ↦ hq (by rw [mem_singleton_iff.1 h'])⟩
  · rintro ⟨hw, hp, hq⟩
    exact ⟨⟨hw, hp⟩, fun h' ↦ hq (mem_singleton_iff.2 (OnePoint.coe_injective h'))⟩

/-- The smooth locus of the disc vertex of the face data. -/
theorem smoothBuildingLocus_faceRef_one (hI : DiscFaceInputs D J μ) {a b : O}
    {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    smoothBuildingLocus D J (faceRef hI f) 1 = closedDisc ∩ {1}ᶜ := by
  have h := DiscGaugeClauses.smoothBuildingLocus_discBuilding_one (D := D) (J := J)
    (comp := ![stationaryRoot D J hI.markedStripData hI.closed z canonicalDomain,
      .disc (faceFibre f).1 (faceRepOut f).val.map])
    (parent := fun _ ↦ 0)
    (link := fun _ ↦ .node ((faceFlag f : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (faceData_valid hI f canonicalDomain (referenceFlag_mem (faceUpper f)) (faceRepOut f)) rfl rfl
  refine h.trans (Set.ext fun w ↦ ?_)
  constructor
  · rintro ⟨hw, hq⟩
    exact ⟨hw, fun h' ↦ hq (by rw [mem_singleton_iff.1 h'])⟩
  · rintro ⟨hw, hq⟩
    exact ⟨hw, fun h' ↦ hq (mem_singleton_iff.2 (OnePoint.coe_injective h'))⟩

/-- **Extraction of the gauge data** from native convergence without the equation clause. -/
theorem faceGaugeData_of_obsConverges (hI : DiscFaceInputs D J μ) {a b : O}
    {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (h : ObsConverges D J ![a, b] (unaryInputs D a b z) z u (faceRef hI f)) :
    ∃ r₀ r₁ : ℕ → SphereAutomorphism, FaceGaugeData (I := I) (rootLimit hI z) (faceFlag f) (faceFibre f).1 (discLimit f)
      ((faceRepOut f).val.map.val.area form) u r₀ r₁ := by
  obtain ⟨r, h1, -, -, h4, h5, -, h7, h8, h10, -⟩ := h
  have hsm0 := smoothBuildingLocus_faceRef_zero hI f
  have hsm1 := smoothBuildingLocus_faceRef_one hI f
  refine ⟨r 0, r 1, ⟨fun K hK hKS y hy k ↦ ?_, fun K hK hKS y hy k ↦ ?_, fun K hK hKS ↦ ?_,
    fun K hK hKS ↦ ?_, fun j w hw hwq ↦ ?_, fun w hw hw1 ↦ ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h0 := affine_of_allChart (b := faceRef hI f) 0 (h1 0) K hK (hsm0 ▸ hKS) y hy k
    rw [hsm0] at h0
    exact h0
  · have h0 := affine_of_allChart (b := faceRef hI f) 1 (h1 1) K hK (hsm1 ▸ hKS) y hy k
    rw [hsm1] at h0
    exact h0
  · exact h5 0 K hK (hsm0 ▸ hKS)
  · exact h5 1 K hK (hsm1 ▸ hKS)
  · have hws : w ∈ smoothBuildingLocus D J (faceRef hI f) 0 := by
      rw [hsm0]
      refine ⟨(PolygonDomain.side_subset_surface canonicalDomain j hw).1, ?_, hwq⟩
      exact (PolygonDomain.side_subset_surface canonicalDomain j hw).2
    have hside : ∀ w' ∈ ({w} : Set ℂ), (w' : OnePoint ℂ) ∈
        ((faceRef hI f).val.component 0).side D J (FloerGeometry.sideLabels ![a, b] j) := by
      rintro w' rfl
      exact ⟨w', ⟨j, rfl, hw⟩, rfl⟩
    filter_upwards [h8 0 (FloerGeometry.sideLabels ![a, b] j) {w} isCompact_singleton
      (singleton_subset_iff.2 hws) hside] with m hm
    exact hm w rfl
  · have hws : w ∈ smoothBuildingLocus D J (faceRef hI f) 1 := by
      rw [hsm1]
      exact ⟨sphere_subset_closedBall hw, hw1⟩
    have hside : ∀ w' ∈ ({w} : Set ℂ), (w' : OnePoint ℂ) ∈
        ((faceRef hI f).val.component 1).side D J (faceFibre f).1 := by
      rintro w' rfl
      classical
      change (w' : OnePoint ℂ) ∈ (if (faceFibre f).1 = (faceFibre f).1 then
        (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅)
      rw [ite_eq_left rfl]
      exact ⟨w', hw, rfl⟩
    filter_upwards [h8 1 (faceFibre f).1 {w} isCompact_singleton
      (singleton_subset_iff.2 hws) hside] with m hm
    exact hm w rfl
  · intro K hK hKq U hU
    exact (h4 (0 : Fin 1) _ _ rfl K hK hKq).1 U hU
  · intro K hK hKq U hU
    exact (h4 (0 : Fin 1) _ _ rfl ∅ isCompact_empty (empty_subset _)).2 K hK hKq U hU
  · obtain ⟨ext, hinj, hends, -, hlim, -⟩ := h7
    have key : ∀ i : Fin 2, ∃ (k : ℕ) (hk : k < 2), ext i = (0, k) ∧
        Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture i : OnePoint ℂ)) atTop
          (𝓝 (canonicalDomain.puncture ⟨k, hk⟩ : OnePoint ℂ)) := by
      intro i
      have hv : (ext i).1 = 0 := by
        by_contra hne
        have h1' : (ext i).1 = 1 := by
          match (ext i).1, hne with
          | 1, _ => rfl
        have he := hends i
        rw [h1'] at he
        change ([] : List C(ChordInterval, M))[(ext i).2]? = _ at he
        simp at he
      have he := hends i
      rw [hv] at he
      change (List.ofFn (D.endPaths ![a, b] (unaryInputs D a b z) z))[(ext i).2]? = _ at he
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 he
      rw [List.length_ofFn] at hk
      refine ⟨(ext i).2, hk, Prod.ext hv rfl, ?_⟩
      have hl := hlim i (canonicalDomain.puncture ⟨(ext i).2, hk⟩ : OnePoint ℂ) (by
        rw [hv]
        change (if h : (ext i).2 < 1 + 1 then
          some (canonicalDomain.puncture ⟨(ext i).2, h⟩ : OnePoint ℂ) else none) = _
        rw [dite_eq_left hk])
      rw [hv] at hl
      exact hl
    obtain ⟨k₀, hk₀, he₀, hl₀⟩ := key 0
    obtain ⟨k₁, hk₁, he₁, hl₁⟩ := key 1
    have hne : k₀ ≠ k₁ := by
      intro hkk
      have : ext 0 = ext 1 := by rw [he₀, he₁, hkk]
      exact absurd (hinj this) (by decide)
    interval_cases k₀ <;> interval_cases k₁
    · exact absurd rfl hne
    · exact Or.inl ⟨hl₀, hl₁⟩
    · exact Or.inr hl₁
    · exact absurd rfl hne
  · have he := h10
    rw [faceParametrized_energy] at he
    exact he

/-- **Gauge data from native convergence.** A sequence of unary configurations converging natively
(`FullConverges`) to the building of a face has the gauge data `FaceGaugeData`. -/
theorem faceGaugeData_of_fullConverges (hI : DiscFaceInputs D J μ) {a b : O}
    {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (h : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f)) :
    ∃ r₀ r₁ : ℕ → SphereAutomorphism, FaceGaugeData (I := I) (rootLimit hI z) (faceFlag f) (faceFibre f).1 (discLimit f)
      ((faceRepOut f).val.map.val.area form) u r₀ r₁ :=
  faceGaugeData_of_obsConverges hI f u (obsConverges_of_fullConverges h)

end JainFirst.Unconditional.DiscNativeConvergence
