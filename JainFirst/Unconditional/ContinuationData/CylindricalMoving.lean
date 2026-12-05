module

public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Native.GluingConstantStrip
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripParameterInverse
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Moving-boundary admissible continuation families on the cylindrical ambient

Constructs `CylindricalContinuationFamily` in both directions (`forward = true` and
`forward = false`) over `ContinuationData.ofStripData (actualSharedData ...)` and the actual
constructed `lowerBrane` / `upperBrane` embeddings, proving:

* exact negative/positive collar boundary tracks and slice smoothness;
* exact planar split `dπ ∘ J = i ∘ dπ` and vanishing exterior Hamiltonian vector field;
* uniform planar confinement of every moving-boundary continuation strip to
  `window (W.C + 3) (W.H + 1)`;
* guaranteed nonempty open free-region visit inside `sourceCore` for every parameter `b` and every
  moving-boundary continuation strip `u`, via the tight unperturbed barrier `window (W.C + 2) W.H`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeContinuationConfinement
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Pairwise.NativePlanarBarrier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

/-! ## Smooth moving-boundary clock lemmas -/

section Clock

/-- `finiteStripParameter` is an exact left inverse of `stripParameter` on all of `ℝ`. -/
theorem finiteStripParameter_stripParameter (s : ℝ) :
    V4.finiteStripParameter (stripParameter s : ℝ) = s := by
  have hd : 0 < 1 + s ^ 2 := by positivity
  have hr : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hd.le
  have h2 : 2 * (stripParameter s : ℝ) - 1 = s / Real.sqrt (1 + s ^ 2) := by
    change 2 * ((1 + s / Real.sqrt (1 + s ^ 2)) / 2) - 1 = s / Real.sqrt (1 + s ^ 2)
    ring
  have h1sub : 1 - (s / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
    rw [div_pow, hsq]
    field_simp [hd.ne']
    ring
  have hsqrt : Real.sqrt (1 / (1 + s ^ 2)) = 1 / Real.sqrt (1 + s ^ 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  unfold V4.finiteStripParameter
  rw [h2, h1sub, hsqrt]
  field_simp [hr.ne']

theorem movingBoundaryClock_mem_Icc (forward : Bool) (c : ChordInterval) :
    movingBoundaryClock forward c ∈ Icc (0 : ℝ) 1 := by
  unfold movingBoundaryClock
  split_ifs
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨by linarith [Real.smoothTransition.le_one (V4.finiteStripParameter (c : ℝ))],
      by linarith [Real.smoothTransition.nonneg (V4.finiteStripParameter (c : ℝ))]⟩
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩
  · exact ⟨zero_le_one, le_refl 1⟩
  · exact ⟨le_refl 0, zero_le_one⟩

theorem movingBoundaryClock_chordStart (forward : Bool) :
    movingBoundaryClock forward chordStart = if forward then 0 else 1 := by
  have hnot : (chordStart : ℝ) ∉ Ioo (0 : ℝ) 1 := by
    change (0 : ℝ) ∉ Ioo (0 : ℝ) 1
    simp
  have hle : (chordStart : ℝ) ≤ 0 := le_refl 0
  unfold movingBoundaryClock
  rw [ite_eq_right hnot, ite_eq_left hle]

theorem movingBoundaryClock_chordFinish (forward : Bool) :
    movingBoundaryClock forward chordFinish = if forward then 1 else 0 := by
  have hnot : (chordFinish : ℝ) ∉ Ioo (0 : ℝ) 1 := by
    change (1 : ℝ) ∉ Ioo (0 : ℝ) 1
    simp
  have hgt : ¬ ((chordFinish : ℝ) ≤ 0) := by
    change ¬ ((1 : ℝ) ≤ 0)
    norm_num
  unfold movingBoundaryClock
  rw [ite_eq_right hnot, ite_eq_right hgt]

theorem movingBoundaryClock_stripParameter (forward : Bool) (s : ℝ) :
    movingBoundaryClock forward (stripParameter s) =
      if forward then Real.smoothTransition s else 1 - Real.smoothTransition s := by
  unfold movingBoundaryClock
  rw [ite_eq_left (stripParameter_val_mem_Ioo s), finiteStripParameter_stripParameter]

theorem movingBoundaryClock_nonpos (forward : Bool) {s : ℝ} (hs : s ≤ 0) :
    movingBoundaryClock forward (stripParameter s) = if forward then 0 else 1 := by
  rw [movingBoundaryClock_stripParameter, Real.smoothTransition.zero_of_nonpos hs]
  cases forward <;> norm_num

theorem movingBoundaryClock_one_le (forward : Bool) {s : ℝ} (hs : 1 ≤ s) :
    movingBoundaryClock forward (stripParameter s) = if forward then 1 else 0 := by
  rw [movingBoundaryClock_stripParameter, Real.smoothTransition.one_of_one_le hs]
  cases forward <;> norm_num

theorem contDiff_movingBoundaryClock_stripParameter (forward : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ movingBoundaryClock forward (stripParameter s)) := by
  have heq : (fun s : ℝ ↦ movingBoundaryClock forward (stripParameter s)) =
      fun s ↦ if forward then Real.smoothTransition s else 1 - Real.smoothTransition s :=
    funext (movingBoundaryClock_stripParameter forward)
  rw [heq]
  cases forward
  · simpa using contDiff_const.sub Real.smoothTransition.contDiff
  · simpa using Real.smoothTransition.contDiff

/-- Joint `C^∞` smoothness of the moving lower profile in `(s, x) ∈ ℝ × ℝ`. -/
theorem contDiff_movingProfile_stripParameter {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (forward : Bool) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ movingProfile W forward (stripParameter q.1) q.2) := by
  have h₀ : ContDiff ℝ ∞ W.outgoingProfile := contDiff_cylindricalTestProfile W.H (W.C + 1)
  have h₁ : ContDiff ℝ ∞ W.incomingProfile := contDiff_cylindricalTestProfile W.H (-W.C - 2)
  have hclk : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ movingBoundaryClock forward (stripParameter q.1)) :=
    (contDiff_movingBoundaryClock_stripParameter forward).comp contDiff_fst
  change ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
    W.outgoingProfile q.2 +
      movingBoundaryClock forward (stripParameter q.1) *
        (W.incomingProfile q.2 - W.outgoingProfile q.2))
  exact (h₀.comp contDiff_snd).add (hclk.mul ((h₁.comp contDiff_snd).sub (h₀.comp contDiff_snd)))

/-- Exact shear straightening identity: the moving lower graph at every compactified coordinate
`c : ChordInterval` is literally the image of the fixed outgoing graph under the complete ambient
complex shear `cylindricalTestComplexShear W.C W.H (movingBoundaryClock forward c)`. -/
theorem movingProfile_eq_shear {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (forward : Bool) (c : ChordInterval) (x : ℝ) :
    cylindricalTestComplexShear W.C W.H (movingBoundaryClock forward c)
        (cobordismFixedPlanarParam W.outgoingProfile x) =
      cobordismFixedPlanarParam (movingProfile W forward c) x :=
  rfl

end Clock

/-! ## Ambient embedding, local retraction, and window topology -/

section AmbientAndWindow

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => RemainingDart edge
local notation "M_cyl" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I_cyl" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD)
local notation "A_cyl" => (ℂ × (Dart E → Vec3))

/-- Smooth ambient inclusion of `CobordismFixedBoundaryAmbient (RD → UnitSphere)` into
`ℂ × (Dart E → Vec3)` via `assemble edge` and `sphereProductInclusion`. -/
def cylAmbientInclusion (p : M_cyl) : A_cyl :=
  (p.1.1, sphereProductInclusion (Dart E) (assemble edge (p.1.2, p.2)))

/-- Open neighborhood of the image of `cylAmbientInclusion` in `ℂ × (Dart E → Vec3)`. -/
def cylAmbientOpen : Set A_cyl :=
  univ ×ˢ (sphereProductAmbientOpen (Dart E) : Set (Dart E → Vec3))

/-- Smooth local retraction from `cylAmbientOpen` back onto `CobordismFixedBoundaryAmbient`. -/
def cylAmbientNormalize (q : A_cyl) : M_cyl :=
  (NativeCylindricalEdgeFirst.toCompactProduct RD).symm
    (q.1, coordinates edge (sphereProductNormalize (Dart E) q.2))

omit [DecidableEq E] in
theorem isOpen_cylAmbientOpen : IsOpen (cylAmbientOpen (E := E)) :=
  isOpen_univ.prod (sphereProductAmbientOpen (Dart E)).isOpen

theorem contMDiff_cylAmbientInclusion :
    ContMDiff I_cyl 𝓘(ℝ, A_cyl) ∞ (cylAmbientInclusion edge) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have h1 : ContMDiff I_cyl 𝓘(ℝ, ℂ) ∞ (fun p : M_cyl ↦ p.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff I_cyl (compactModel edge) ∞ (fun p : M_cyl ↦ (p.1.2, p.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have h3 : ContMDiff I_cyl 𝓘(ℝ, Dart E → Vec3) ∞
      (fun p : M_cyl ↦ sphereProductInclusion (Dart E) (assemble edge (p.1.2, p.2))) :=
    (sphereProductInclusion_contMDiff (Dart E)).comp ((contMDiff_assemble edge).comp h2)
  exact h1.prodMk_space h3

theorem contMDiffOn_cylAmbientNormalize :
    ContMDiffOn 𝓘(ℝ, A_cyl) I_cyl ∞ (cylAmbientNormalize edge) (cylAmbientOpen (E := E)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have h1 : ContMDiffOn 𝓘(ℝ, A_cyl) 𝓘(ℝ, ℂ) ∞ (Prod.fst : A_cyl → ℂ) (cylAmbientOpen (E := E)) :=
    contDiff_fst.contMDiff.contMDiffOn
  have hnorm : ContMDiffOn 𝓘(ℝ, A_cyl) (sphereProductModel (Dart E)) ∞
      (fun q : A_cyl ↦ sphereProductNormalize (Dart E) q.2) (cylAmbientOpen (E := E)) :=
    (contMDiffOn_sphereProductNormalize (Dart E)).comp contDiff_snd.contMDiff.contMDiffOn
      (fun _ hq ↦ hq.2)
  have h2 : ContMDiffOn 𝓘(ℝ, A_cyl) (compactModel edge) ∞
      (fun q : A_cyl ↦ coordinates edge (sphereProductNormalize (Dart E) q.2))
      (cylAmbientOpen (E := E)) :=
    (contMDiff_coordinates edge).comp_contMDiffOn hnorm
  exact (NativeCylindricalEdgeFirst.toCompactProduct RD).symm.contMDiff.comp_contMDiffOn
    (h1.prodMk h2)

theorem mapsTo_cylAmbientInclusion :
    MapsTo (cylAmbientInclusion edge) univ (cylAmbientOpen (E := E)) :=
  fun _ _ ↦ ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen (Dart E) _⟩

theorem leftInverse_cylAmbientNormalize :
    LeftInverse (cylAmbientNormalize edge) (cylAmbientInclusion edge) := by
  intro p
  dsimp only [cylAmbientNormalize, cylAmbientInclusion]
  rw [sphereProductNormalize_inclusion, coordinates_assemble,
    NativeCylindricalEdgeFirst.toCompactProduct_symm_apply]

theorem isOpen_cylindricalOpenPerturbationRegion {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    IsOpen (cylindricalOpenPerturbationRegion edge W) :=
  isOpen_interior.preimage (NativeCylindricalEdgeFirst.planarProjection RD).contMDiff.continuous

theorem isCompact_cylindricalCompactPerturbationRegion {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    IsCompact (cylindricalCompactPerturbationRegion edge W) := by
  have heq : cylindricalCompactPerturbationRegion edge W =
      (cylindricalConfinementWindow W ×ˢ (univ : Set (UnitSphere × UnitSphere))) ×ˢ
        (univ : Set (RD → UnitSphere)) := by
    ext p
    simp [cylindricalCompactPerturbationRegion, NativeCylindricalEdgeFirst.planarProjection]
  rw [heq]
  exact ((isCompact_window (W.C + 3) (W.H + 1)).prod isCompact_univ).prod isCompact_univ

theorem tight_window_subset_interior_confinement {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    window (W.C + 2) W.H ⊆ interior (cylindricalConfinementWindow W) := by
  let S_open : Set ℂ := {z : ℂ | |z.re| < W.C + 3 ∧ |z.im| < W.H + 1}
  have hS_open : IsOpen S_open :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hS_sub : S_open ⊆ cylindricalConfinementWindow W := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  intro z hz
  exact interior_maximal hS_sub hS_open ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem compl_cylindricalOpen_subset_closure_compl_compact {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    (cylindricalOpenPerturbationRegion edge W)ᶜ ⊆
      closure ((cylindricalCompactPerturbationRegion edge W)ᶜ) := by
  intro p hp
  have hp_cl : p.1.1 ∈ closure ((cylindricalConfinementWindow W)ᶜ) := by
    rw [closure_compl]
    exact hp
  rw [mem_closure_iff_nhds]
  intro U hU
  let g : ℂ → M_cyl := fun z ↦ ((z, p.1.2), p.2)
  have hg_cont : Continuous g :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hgU : g ⁻¹' U ∈ 𝓝 p.1.1 := hg_cont.continuousAt.preimage_mem_nhds hU
  obtain ⟨w, hwU, hwC⟩ := mem_closure_iff_nhds.1 hp_cl (g ⁻¹' U) hgU
  exact ⟨g w, hwU, hwC⟩

end AmbientAndWindow

/-! ## Boundary-window checks and construction of `CylindricalContinuationFamily` -/

section Construction

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M_cyl" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I_cyl" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD)

/-- Helper: `ContinuationData.ofStripData A` has exact strip data `A` on any longitudinal subset. -/
private theorem exactOnStripData_ofStripData {E' H' M' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {form : SmoothTwoForm I' M'} (A : StripData form) (Sset : Set ℝ) :
    (ContinuationData.ofStripData A).ExactOnStripData A Sset where
  hamiltonian _ _ _ _ := rfl
  complexStructure _ _ t x := by
    ext v
    simp only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

omit [Fintype V] in
/-- Unified window bounds for end chords, moving lower track, and fixed upper track for any window
`window R_w B_w` containing the tight unperturbed rectangle `window (W.C + 2) W.H`. -/
private theorem cylindrical_boundary_window_bounds
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (forward : Bool) {R_w B_w : ℝ} (hRw : W.C + 2 ≤ R_w) (hBw : W.H ≤ B_w) :
    let F_win : Finset ℝ :=
      {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
        -4 * R * GraphTrace.horizontalTraceRotation.im}
    (∀ (c : ChordInterval), (c = chordStart ∨ c = chordFinish) →
      ∀ (ch : HamiltonianChord
        (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward c)
        (upperBrane edge hR s).support) (t : ChordInterval),
      NativeCylindricalEdgeFirst.planarProjection RD (ch.val t) ∈ window R_w B_w) ∧
    (∀ (c : ChordInterval) (p : M_cyl),
      p ∈ movingLowerTrack G edge hRef upper hUpper W a_cyl forward c →
      |(NativeCylindricalEdgeFirst.planarProjection RD p).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD p).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD p).im ∈ F_win)) ∧
    (∀ (p : M_cyl), p ∈ (upperBrane edge hR s).support →
      |(NativeCylindricalEdgeFirst.planarProjection RD p).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD p).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD p).im ∈ F_win)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- End chords (constant by zero Hamiltonian, at outgoing or incoming crossings)
    intro c hc ch t
    have hconst : ch.val t = ch.val chordStart :=
      Native.Gluing.chord_constant_of_zeroHamiltonian _
        (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl _) ch t
    have hconst_fin : ch.val chordFinish = ch.val chordStart :=
      Native.Gluing.chord_constant_of_zeroHamiltonian _
        (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl _) ch chordFinish
    let p := ch.val chordStart
    have hp_low : p ∈ movingLowerTrack G edge hRef upper hUpper W a_cyl forward c := ch.property.1
    have hp_up : p ∈ cobordismFixedBoundaryUpper hR (remainingStage edge s) := by
      rw [← upperBrane_support edge hR s]
      simpa only [p, ← hconst_fin] using ch.property.2.1
    rw [hconst]
    have hclk : movingBoundaryClock forward c = 0 ∨ movingBoundaryClock forward c = 1 := by
      rcases hc with rfl | rfl
      · rw [movingBoundaryClock_chordStart]; cases forward <;> simp
      · rw [movingBoundaryClock_chordFinish]; cases forward <;> simp
    rcases hp_low with ⟨⟨x, hx⟩, _⟩
    have hproj : NativeCylindricalEdgeFirst.planarProjection RD p = p.1.1 := rfl
    rw [hproj, ← hx]
    rcases hclk with h0 | h1
    · have hprof : movingProfile W forward c = W.outgoingProfile := by
        funext y
        simp [movingProfile, h0, PlanarGraphContinuation.height]
      rw [hprof] at hx ⊢
      have htr : (cobordismFixedPlanarParam W.outgoingProfile x, p.1.2) ∈ cylindricalTrace hR := by
        simpa only [hx] using hp_up.1
      have hinc := (W.outgoing_incidence x p.1.2).1 htr
      have hcross := W.outgoingCrossing_mem
      have hht := W.outgoing_height_mem
      have hy : W.outgoingProfile x = -4 * R * GraphTrace.horizontalTraceRotation.im := by
        rw [hinc.1]
        exact (W.outgoing_level_iff W.outgoingCrossing).2 rfl
      refine ⟨?_, ?_⟩
      · change |x| ≤ R_w
        rw [hinc.1, abs_le]
        exact ⟨by linarith [W.Cpos, hcross.1], by linarith [hcross.2]⟩
      · change |W.outgoingProfile x| ≤ B_w
        rw [hy, abs_le]
        exact ⟨by linarith [hht.1], by linarith [hht.2]⟩
    · have hprof : movingProfile W forward c = W.incomingProfile := by
        funext y
        simp [movingProfile, h1, PlanarGraphContinuation.height]
      rw [hprof] at hx ⊢
      have htr : (cobordismFixedPlanarParam W.incomingProfile x, p.1.2) ∈ cylindricalTrace hR := by
        simpa only [hx] using hp_up.1
      rcases (W.incoming_incidence x p.1.2).1 htr with ⟨hxeq, _⟩ | ⟨hxeq, _⟩
      · have hcross := W.torusCrossing_mem
        have hy : W.incomingProfile x = 0 := by
          rw [hxeq]
          exact (W.torus_level_iff W.torusCrossing).2 rfl
        refine ⟨?_, ?_⟩
        · change |x| ≤ R_w
          rw [hxeq, abs_le]
          exact ⟨by linarith [hcross.1], by linarith [W.Cpos, hcross.2]⟩
        · change |W.incomingProfile x| ≤ B_w
          rw [hy, abs_zero]
          linarith [W.Hpos]
      · have hcross := W.antidiagonalCrossing_mem
        have hht := W.antidiagonal_height_mem
        have hy : W.incomingProfile x = 8 * R * GraphTrace.horizontalTraceRotation.im := by
          rw [hxeq]
          exact (W.antidiagonal_level_iff W.antidiagonalCrossing).2 rfl
        refine ⟨?_, ?_⟩
        · change |x| ≤ R_w
          rw [hxeq, abs_le]
          exact ⟨by linarith [hcross.1], by linarith [W.Cpos, hcross.2]⟩
        · change |W.incomingProfile x| ≤ B_w
          rw [hy, abs_le]
          exact ⟨by linarith [hht.1], by linarith [hht.2]⟩
  · -- Moving lower boundary track
    intro c p hp
    rcases hp with ⟨⟨x, hx⟩, _⟩
    have hre : (NativeCylindricalEdgeFirst.planarProjection RD p).re = x := by
      change p.1.1.re = x
      rw [← hx]
      rfl
    have him : (NativeCylindricalEdgeFirst.planarProjection RD p).im =
        movingProfile W forward c x := by
      change p.1.1.im = _
      rw [← hx]
      rfl
    rw [hre, him]
    refine ⟨(cylindricalTestProfiles_moving_bounds W.Hpos.le W.C
      (movingBoundaryClock_mem_Icc forward c) x).trans hBw, fun hgt ↦ ?_⟩
    have hgt' : W.C + 2 < |x| := lt_of_le_of_lt hRw hgt
    rcases lt_abs.1 hgt' with hpos | hneg
    · have ht := (cylindricalTestProfiles_moving_tails W.Cpos W.H
        (movingBoundaryClock forward c)).2 x hpos.le
      change movingProfile W forward c x = -W.H at ht
      rw [ht]
      simp
    · have ht := (cylindricalTestProfiles_moving_tails W.Cpos W.H
        (movingBoundaryClock forward c)).1 x (by linarith)
      change movingProfile W forward c x = W.H at ht
      rw [ht]
      simp
  · -- Fixed upper boundary track
    intro p hp
    rw [upperBrane_support edge hR s] at hp
    have htr : p.1 ∈ cylindricalTrace hR := hp.1
    refine ⟨(W.band p.1 htr).trans (W.band_lt_H.le.trans hBw), fun hgt ↦ ?_⟩
    change R_w < |p.1.1.re| at hgt
    have hgt' : W.C < |p.1.1.re| := by linarith [W.Cpos]
    rcases lt_abs.1 hgt' with hpos | hneg
    · have hr := (W.right p.1 hpos).1 htr
      change p.1.1.im ∈ _
      rw [hr.1]
      simp
    · rcases (W.left p.1 (by linarith)).1 htr with htor | hanti
      · change p.1.1.im ∈ _
        rw [htor.1]
        simp
      · change p.1.1.im ∈ _
        rw [hanti.1]
        simp

/-- Construct `CylindricalContinuationFamily` for any selected edge, window, stage, compatible
references, retained height, and direction (`forward = true` or `forward = false`). -/
theorem exists_cylindricalContinuationFamily
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (forward : Bool) :
    Nonempty (CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  let A_shared := actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im)
  let D₀ := ContinuationData.ofStripData A_shared
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  -- Build smooth target cutoff `χ_target p = χ_ℂ (planarProjection p)` with support `O_target`.
  obtain ⟨χ_ℂ, hχC_supp, hχC_smooth, _⟩ :=
    (isOpen_interior : IsOpen (interior (cylindricalConfinementWindow W))).exists_contDiff_support_eq
      (n := (⊤ : ℕ∞))
  let χ_target : M_cyl → ℝ := fun p ↦ χ_ℂ (NativeCylindricalEdgeFirst.planarProjection RD p)
  have hχT_smooth : ContMDiff I_cyl 𝓘(ℝ) ∞ χ_target :=
    hχC_smooth.contMDiff.comp (NativeCylindricalEdgeFirst.planarProjection RD).contMDiff
  have hχT_supp : Function.support χ_target = cylindricalOpenPerturbationRegion edge W := by
    ext p
    change χ_ℂ (NativeCylindricalEdgeFirst.planarProjection RD p) ≠ 0 ↔
      NativeCylindricalEdgeFirst.planarProjection RD p ∈ interior (cylindricalConfinementWindow W)
    rw [← hχC_supp]
    rfl
  obtain ⟨fam⟩ := exists_admissibleContinuationFamily
    (hω := hω)
    (ι := cylAmbientInclusion edge)
    (normalize := cylAmbientNormalize edge)
    (U := cylAmbientOpen (E := E))
    (hU := isOpen_cylAmbientOpen (E := E))
    (hι := contMDiff_cylAmbientInclusion edge)
    (hN := contMDiffOn_cylAmbientNormalize edge)
    (hdom := mapsTo_cylAmbientInclusion edge)
    (hleft := leftInverse_cylAmbientNormalize edge)
    (D₀ := D₀) (P_minus := A_shared) (P_plus := A_shared)
    (hNeg := exactOnStripData_ofStripData A_shared (Iic 0))
    (hPos := exactOnStripData_ofStripData A_shared (Ici 1))
    (O_target := cylindricalOpenPerturbationRegion edge W)
    (K_target := cylindricalCompactPerturbationRegion edge W)
    (hO := isOpen_cylindricalOpenPerturbationRegion edge W)
    (hK := isCompact_cylindricalCompactPerturbationRegion edge W)
    (hOK := preimage_mono interior_subset)
    (χ_target := χ_target) (hχT := hχT_smooth) (hχT_supp := hχT_supp)
  have hLowerSliceSmooth (c : ChordInterval) : ContDiff ℝ ∞ (movingProfile W forward c) :=
    contDiff_cylindricalTestProfiles_moving W.C W.H (movingBoundaryClock forward c)
  have hPlanarJ : ∀ (b : Λ) (z : ℝ × ℝ) (p : M_cyl) (v : TangentSpace I_cyl p),
      mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p
        ((fam.data b).complexStructure.tangentEndomorphism (z, p) v) =
        Complex.I * mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p v := by
    intro b z p v
    rw [fam.sameComplexStructure b]
    change mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p
      (A_shared.complexStructure.tangentEndomorphism (z.2, p) v) = _
    exact NativeCylindricalEdgeFirst.data_projection_J RD _ _ _ z.2 p v
  have hDataX_eq (b : Λ) (z : ℝ × ℝ) (p : M_cyl) :
      (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ (fam.data b).hamiltonian (z, y)) p =
      (-1 : ℝ) • (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ fam.perturbation b (z, y)) p := by
    have hfun : (fun y : M_cyl ↦ (fam.data b).hamiltonian (z, y)) =
        (-1 : ℝ) • (fun y : M_cyl ↦ fam.perturbation b (z, y)) := by
      funext y
      rw [fam.data_def b]
      simp only [ContinuationData.perturbHamiltonian_apply, Pi.smul_apply, smul_eq_mul]
      have hD0_zero : D₀.hamiltonian (z, y) = 0 := rfl
      rw [hD0_zero]
      ring
    rw [hfun, SmoothTwoForm.hamiltonianVectorField_const_smul]
  have hExtX : ∀ (b : Λ) (z : ℝ × ℝ) (p : M_cyl),
      NativeCylindricalEdgeFirst.planarProjection RD p ∉ cylindricalConfinementWindow W →
        (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
          (fun y ↦ (fam.data b).hamiltonian (z, y)) p = 0 := by
    intro b z p hp
    rw [hDataX_eq]
    have hcl : p ∈ closure ((cylindricalCompactPerturbationRegion edge W)ᶜ) :=
      subset_closure hp
    rw [fam.hamiltonianVectorField_perturbation_zero b z p (Or.inr hcl), smul_zero]
  refine ⟨⟨fam, ?_, ?_, hLowerSliceSmooth, ?_, upperBrane_support edge hR s, hPlanarJ, hExtX, ?_, ?_⟩⟩
  · -- `lower_negative_collar`
    intro c hc
    have hclk : movingBoundaryClock forward c = if forward then 0 else 1 := by
      rcases hc with rfl | ⟨r, hr, rfl⟩
      · exact movingBoundaryClock_chordStart forward
      · exact movingBoundaryClock_nonpos forward hr
    cases forward with
    | true =>
      simp only [ite_true] at hclk ⊢
      have hprof : movingProfile W true c = W.outgoingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hclk ⊢
      have hprof : movingProfile W false c = W.incomingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
  · -- `lower_positive_collar`
    intro c hc
    have hclk : movingBoundaryClock forward c = if forward then 1 else 0 := by
      rcases hc with rfl | ⟨r, hr, rfl⟩
      · exact movingBoundaryClock_chordFinish forward
      · exact movingBoundaryClock_one_le forward hr
    cases forward with
    | true =>
      simp only [ite_true] at hclk ⊢
      have hprof : movingProfile W true c = W.incomingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hclk ⊢
      have hprof : movingProfile W false c = W.outgoingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
  · -- `lower_slice_support`
    intro c
    rw [lowerBrane_support]
    rfl
  · -- `uniform_confinement`
    intro b input output u
    obtain ⟨hCh, hLow, hUp⟩ := cylindrical_boundary_window_bounds G edge hRef upper hUpper hR W s
      a_cyl forward (R_w := W.C + 3) (B_w := W.H + 1) (by linarith) (by linarith)
    exact native_continuation_mem_window (NativeCylindricalEdgeFirst.planarProjection RD) u
      (W.C + 3) (W.H + 1)
      {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
        -4 * R * GraphTrace.horizontalTraceRotation.im}
      (hCh chordFinish (Or.inr rfl) input)
      (hCh chordStart (Or.inl rfl) output)
      hLow
      (fun _ p hp ↦ hUp p hp)
      (fun z p _ v ↦ hPlanarJ b z p v)
      (fun z p hp ↦ by rw [hExtX b z p hp, map_zero])
  · -- `free_region_visit`
    intro b input output u
    let W_u : Set ℂ := sourceCore ∩
      (fun z : ℂ ↦ stripMap u.map (ρ z)) ⁻¹' cylindricalOpenPerturbationRegion edge W
    have hW_open : IsOpen W_u :=
      isOpen_sourceCore.inter
        ((isOpen_cylindricalOpenPerturbationRegion edge W).preimage
          (u.continuous_stripMap.comp (ρ).continuous))
    refine ⟨W_u, hW_open, ?_, inter_subset_left, fun z hz ↦ hz.2⟩
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hAvoid : ∀ z ∈ sourceCore,
        stripMap u.map (ρ z) ∉ cylindricalOpenPerturbationRegion edge W := by
      intro z hz hmem
      have : z ∈ W_u := ⟨hz, hmem⟩
      rw [hEmpty] at this
      exact this
    -- Since `u` avoids `O_target` on `sourceCore`, `X_{data b}` vanishes along `u` everywhere!
    have hHolAll : DifferentiableOn ℂ
        (complexStripMap (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u))
        (Complex.im ⁻¹' Ioo (0 : ℝ) 1) := by
      intro z hz
      refine (projectedMap_differentiableAt (NativeCylindricalEdgeFirst.planarProjection RD) u hz
        (fun v ↦ hPlanarJ b (z.re, z.im) (stripMap u.map (z.re, z.im)) v) ?_).differentiableWithinAt
      rw [hDataX_eq]
      have hX0 : (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
          (fun y ↦ fam.perturbation b ((z.re, z.im), y)) (stripMap u.map (z.re, z.im)) = 0 := by
        by_cases hzs : z ∈ sourceCore
        · have hcl : stripMap u.map (z.re, z.im) ∈
              closure ((cylindricalCompactPerturbationRegion edge W)ᶜ) :=
            compl_cylindricalOpen_subset_closure_compl_compact edge W (hAvoid z hzs)
          exact fam.hamiltonianVectorField_perturbation_zero b (z.re, z.im) _ (Or.inr hcl)
        · have hnot : ((z.re, z.im) : ℝ × ℝ) ∉ ρ '' sourceCore := by
            rintro ⟨z', hz', heq⟩
            have : z' = z := (ρ).injective heq
            exact hzs (this ▸ hz')
          exact fam.hamiltonianVectorField_perturbation_zero b (z.re, z.im) _ (Or.inl hnot)
      rw [hX0, smul_zero, map_zero]
    -- Apply tight-window confinement (`W.C + 2`, `W.H`) to the globally holomorphic projection.
    obtain ⟨hCh, hLow, hUp⟩ := cylindrical_boundary_window_bounds G edge hRef upper hUpper hR W s
      a_cyl forward (R_w := W.C + 2) (B_w := W.H) le_rfl le_rfl
    have hTight : ∀ p : ChordInterval × ChordInterval,
        NativeCylindricalEdgeFirst.planarProjection RD (u.map p) ∈ window (W.C + 2) W.H := by
      apply compactified_mem_window
        (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u) (W.C + 2) W.H
        {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
          -4 * R * GraphTrace.horizontalTraceRotation.im}
      · intro t
        change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordStart, t)) ∈ _
        rw [u.atOutput]
        exact hCh chordStart (Or.inl rfl) output t
      · intro t
        change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordFinish, t)) ∈ _
        rw [u.atInput]
        exact hCh chordFinish (Or.inr rfl) input t
      · exact fun c ↦ hLow c _ (u.atLower c)
      · exact fun c ↦ hUp _ (u.atUpper c)
      · intro z hz _
        exact hHolAll.analyticAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)
    let z₀ : ℂ := ⟨1 / 2, 1 / 2⟩
    have hz₀ : z₀ ∈ sourceCore := by norm_num [sourceCore, z₀]
    have hmem : stripMap u.map (ρ z₀) ∈ cylindricalOpenPerturbationRegion edge W :=
      tight_window_subset_interior_confinement W
        (hTight (stripParameter (1 / 2), chordParameter (1 / 2)))
    exact hAvoid z₀ hz₀ hmem

/-- Every parameter member `b : Λ` of a `CylindricalContinuationFamily` retains the exact moving
lower structure `actualCompactLower` along the entire moving lower boundary (`t = 0`). -/
theorem cylindricalFamily_lower_structure
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {hRef : (sphereProductForm (Dart E)).Compatible Jref}
    {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere)}
    {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {W : NativeCylindricalTestWindow hR} {s : Finset E} {a_cyl : Dart E → Vec3}
    {forward : Bool}
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
    (b : Λ) (s_len : ℝ) (r x : ℝ) (m : Compact edge)
    (v : TangentSpace I_cyl
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) :
    let J₀ := actualCompactLower edge hRef upper hUpper a_cyl
    (K.family.data b).complexStructure.tangentEndomorphism
      ((s_len, 0), ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) v =
      ((Complex.I * v.1.1, (J₀.toEndomorphism m (v.1.2, v.2)).1),
        (J₀.toEndomorphism m (v.1.2, v.2)).2) := by
  rw [K.family.sameComplexStructure b]
  change (actualSharedData edge hRef upper hUpper s a_cyl
    (R * horizontalTraceRotation.im)).complexStructure.tangentEndomorphism
      (0, ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) v = _
  exact actualSharedData_at_moving_lower edge hRef upper hUpper W s a_cyl r x m v

/-- Every parameter member `b : Λ` of a `CylindricalContinuationFamily` retains the exact
original full-dart end complex structure along every selected end fibre `i : Fin 3`. -/
theorem cylindricalFamily_end_fibre_structure
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {hRef : (sphereProductForm (Dart E)).Compatible Jref}
    {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere)}
    {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {W : NativeCylindricalTestWindow hR} {s : Finset E} {a_cyl : Dart E → Vec3}
    {forward : Bool}
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
    (b : Λ) (s_len : ℝ) (i : Fin 3) (t : ℝ) (x : Compact edge)
    (v : TangentSpace I_cyl ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    let P := originalFinalData hRef upper hUpper a_cyl (endIndex edge s i)
    let p := ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)
    ((K.family.data b).complexStructure.tangentEndomorphism ((s_len, t), p) v).1.1 =
        Complex.I * v.1.1 ∧
      mfderiv (compactModel edge) (sphereProductModel (Dart E)) (assemble edge) x
        (((K.family.data b).complexStructure.tangentEndomorphism ((s_len, t), p) v).1.2,
          ((K.family.data b).complexStructure.tangentEndomorphism ((s_len, t), p) v).2) =
        P.complexStructure.tangentEndomorphism (t, assemble edge x)
          (mfderiv (compactModel edge) (sphereProductModel (Dart E)) (assemble edge) x
            (v.1.2, v.2)) := by
  dsimp only
  rw [K.family.sameComplexStructure b]
  have h := actualSharedData_at_selected_end edge hRef upper hUpper W s a_cyl i t x v
  exact ⟨h.2.1, h.2.2⟩

end Construction

end JainFirst.Unconditional.ContinuationData
