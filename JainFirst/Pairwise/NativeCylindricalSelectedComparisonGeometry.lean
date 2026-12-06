module

public import JainFirst.Unconditional.ContinuationData.PerturbationCore
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.NativeContinuationConfinement
public import JainFirst.Floer.PlanarGraphContinuation
public import JainFirst.Floer.StripParameterInverse
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Native.GluingConstantStrip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripParameterInverse

/-!
# Geometry of comparison families retaining the selected cylindrical datum

The moving clock, boundary graphs and target rectangles have the same literal
formulas as the original baseline comparison.  They are independent of its
complex structure, so they also apply when the selected datum is nonsplit in
the compact perturbation region.  The ambient embedding and retraction supply
the existing generic Hamiltonian-family construction on this noncompact target.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Cylindrical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

/-- Smooth moving-boundary interpolation clock extended to the compactified strip coordinate
`ChordInterval`: equal to `0` on `s ≤ 0` (including `chordStart`) and `1` on `s ≥ 1` (including
`chordFinish`) when `forward = true`, and `1 - r` when `forward = false`. -/
def movingBoundaryClock (forward : Bool) (c : ChordInterval) : ℝ :=
  if (c : ℝ) ∈ Ioo (0 : ℝ) 1 then
    let r := Real.smoothTransition (V4.finiteStripParameter (c : ℝ))
    if forward then r else 1 - r
  else if (c : ℝ) ≤ 0 then
    if forward then 0 else 1
  else
    if forward then 1 else 0

/-- The interpolating planar test profile at compactified coordinate `c : ChordInterval`. -/
def movingProfile {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) (c : ChordInterval) : ℝ → ℝ :=
  PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
    (movingBoundaryClock forward c)

/-- The compactified moving lower boundary track on `CobordismFixedBoundaryAmbient`. -/
def movingLowerTrack {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)} (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3) (forward : Bool) (c : ChordInterval) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  cobordismFixedBoundaryLower (movingProfile W forward c)
    (compactSupport edge (originalMovedLower G hRef upper hUpper a_cyl))

/-- The fixed planar confinement window strictly containing the unperturbed tight window
`window (W.C + 2) W.H` in its interior. -/
def cylindricalConfinementWindow {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set ℂ :=
  window (W.C + 3) (W.H + 1)

/-- Open interior of the cylindrical confinement window, serving as the target perturbation
support region. -/
def cylindricalOpenPerturbationRegion {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) ⁻¹'
    interior (cylindricalConfinementWindow W)

/-- Closed target perturbation support region `π ⁻¹' window (W.C + 3) (W.H + 1)` (compact in the
cylindrical ambient because the fibre `(S² × S²) × (RD → S²)` is compact). -/
def cylindricalCompactPerturbationRegion {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) ⁻¹'
    cylindricalConfinementWindow W

end Cylindrical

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

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
