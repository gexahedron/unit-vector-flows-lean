module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtraction
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentRayReadout
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! Original cylindrical continuation necks: exact local native density and
original moving/fixed coefficients, with no replacement of their limits. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

/-- Euclidean embedding for the metric used by the neck estimate. Its
use does not change any native map or any measured strip energy. -/
abbrev CylindricalNeckAmbient {E : Type} [Fintype E] (edge : E) :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (R2 × ((ℂ × (Vec3 × Vec3)) × (RemainingDart edge → Vec3)))))

def cylindricalNeckEuclideanReadback : R2 × Target → CylindricalNeckAmbient edge :=
  let f : (R2 × Y) ≃L[ℝ] CylindricalNeckAmbient edge :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [CylindricalNeckAmbient,finrank_euclideanSpace])
  (f : (R2 × Y) → CylindricalNeckAmbient edge) ∘ eG

theorem cylindrical_neck_euclidean_embedding :
    IsEmbedding (cylindricalNeckEuclideanReadback (edge := edge)) ∧
      ContMDiff Ig 𝓘(ℝ,CylindricalNeckAmbient edge) ∞
        (cylindricalNeckEuclideanReadback (edge := edge)) := by
  let f : (R2 × Y) ≃L[ℝ] CylindricalNeckAmbient edge :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [CylindricalNeckAmbient,finrank_euclideanSpace])
  exact ⟨f.toHomeomorph.isEmbedding.comp
      (retained_cylindrical_bubble_graph_embedding (edge := edge)).isEmbedding,
    f.contDiff.contMDiff.comp
      (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion.contMDiff⟩

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))

/-- Geometric price of the shrinking annulus: Euclidean source area plus
original shifted physical continuation density, not augmented graph area. -/
def cylindricalSelectedInteriorPaddedMass {D : ContinuationData Ω}
    {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (n : ℕ) (z : ℂ) (ε ρ α β : ℝ) : ℝ :=
  let T := interiorNeckAnnulus z (ε*α/2) (2*(ρ*β))
  volume.real T + ∫ w in T, selectedShiftedBubbleDensity u σ shift n w

/-- Exact selected physical attachment on an interior nested neck. The
only energy premise is eventual small cost on the actual padded annuli. -/
def CylindricalSelectedInteriorNeck {D : ContinuationData Ω}
    {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (K' : Set Target) (q : R2) (x : Target) : Prop :=
  let w := selectedBubbleWindowMap u σ shift
  ∃ η > 0, ∃ θ > 0,
    ∀ {z : ℕ → ℂ} {ε ρ : ℕ → ℝ},
    Tendsto z atTop (𝓝 (LInv q)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
    Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
    Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
    ∀ {α β : ℝ}, 0 < α → 0 < β →
    (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
      (z n) (ε n) (ρ n) α β < θ) →
    (∀ᶠ n in atTop, let qn := L (z n + (ρ n*β : ℝ));
      dist (en (qn,w n qn)) (en (q,x)) < η) →
    ∀ {parent child : ℝ → Target} {y : Target},
    MapsTo parent univ K' → MapsTo child univ K' → y ∈ K' →
    Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
    (∀ t ∈ Ioo 0 (2*β/3), Tendsto (fun n ↦ w n (L (z n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
    (∀ T ≥ 2*α, Tendsto (fun n ↦ w n (L (z n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) →
    x = y

private theorem eventually_cylindrical_annulus_subset
    {z : ℕ → ℂ} {ρ α : ℕ → ℝ} {β : ℝ} {q : ℂ} {O : Set ℂ}
    (hO : O ∈ 𝓝 q) (hz : Tendsto z atTop (𝓝 q)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, interiorNeckAnnulus (z n) (α n) (2*(ρ n*β)) ⊆ O := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 hO
  have hρ' : Tendsto (fun n ↦ 2*(ρ n*β)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul,mul_zero] using (hρ.mul_const β).const_mul 2
  filter_upwards [hz.eventually (ball_mem_nhds q (half_pos hr)),
    hρ'.eventually (Iio_mem_nhds (half_pos hr))] with n hn hn' v hv
  apply hsub
  apply mem_ball.2
  have hvn : dist v (z n) ≤ 2*(ρ n*β) := by
    rw [dist_eq_norm]
    exact hv.2
  exact (dist_triangle v (z n) q).trans_lt (by linarith [mem_ball.1 hn])

theorem cylindrical_selected_interior_neck_of_graph_input
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : (R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))
    {q : R2} (hq : q ∈ openStrip) {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {x : Target} (hx : x ∈ K') : CylindricalSelectedInteriorNeck u σ shift K' q x := by
  let w := selectedBubbleWindowMap u σ shift
  let O := SO ∩ L ⁻¹' ball q 1
  let U := L '' O
  have hqO : LInv q ∈ O := by
    have h : L (LInv q) = q := Complex.equivRealProdCLM.apply_symm_apply q
    exact ⟨show (L (LInv q)).2 ∈ Ioo (0 : ℝ) 1 by rwa [h],
      show L (LInv q) ∈ ball q 1 by rw [h]; exact mem_ball_self one_pos⟩
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
    (isOpen_ball.preimage Complex.equivRealProdCLM.continuous)
  have hU : IsOpen U := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
  have hUS : U ⊆ Floer.closedStrip := by
    rintro _ ⟨v,hv,rfl⟩
    exact Ioo_subset_Icc_self hv.1
  have hUA : U ⊆ closedBall q 1 := by
    rintro _ ⟨v,hv,rfl⟩
    exact ball_subset_closedBall hv.2
  obtain ⟨he,heS⟩ := cylindrical_neck_euclidean_embedding (edge := edge)
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_native_interior_neck_attachment hΩ D'
    he heS (isCompact_closedBall q 1) hK (mem_closedBall_self zero_le_one) hx
  refine ⟨η,hη,θ,hθ,?_⟩
  intro z ε ρ hz hε hρ hε₀ hρ₀ hRatio α β hα hβ hMass hAnchor parent child y
    hPK hCK hy hParent hChild hOut hIn
  refine hMatch hz hε hρ hε₀ hρ₀ hRatio hα hβ ?_ hAnchor hy
    (fun t ↦ hPK (mem_univ t)) (fun r ↦ hCK (mem_univ r)) hParent hChild hOut hIn
  filter_upwards [hData.native,hMass,eventually_cylindrical_annulus_subset
    (α := fun n ↦ ε n*α/2) (β := β) (hO.mem_nhds hqO) hz hρ₀] with n hn hm hTO
  let T := interiorNeckAnnulus (z n) (ε n*α/2) (2*(ρ n*β))
  have hT : MeasurableSet T := (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
  have hEq (v : ℂ) (hv : v ∈ T) :
      selectedShiftedBubbleDensity u σ shift n v = localContinuationDensity D' (w n) (L v) :=
    let h := hTO hv
    (hn v ⟨h.1,ball_subset_closedBall h.2⟩).2
  have hInt := (selected_shifted_bubble_density_control u σ shift n).1.integrableOn (s := T)
  refine ⟨U,hU,hUA,(((u (σ n)).compactStripShift_smooth (shift n)).mono hUS).of_le (by simp),
    (hConf n).mono hUS subset_rfl,fun v hv ↦ mem_image_of_mem _ (hTO hv),?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (hn v ⟨hv.1,ball_subset_closedBall hv.2⟩).1
  · exact hInt.congr_fun hEq hT
  · rw [← setIntegral_congr_fun hT hEq]
    exact hm

/-- The selected original compact cylinder confines each literal shifted
prelimit map, including both edges and both autonomous directions. -/
theorem retained_cylindrical_neck_confined
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (n : ℕ) :
    MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip Bret := by
  intro z hz
  rw [selectedBubbleWindowMap_eq]
  exact K.uniform_confinement c (u (σ n))
    (stripParameter (z+(shift n,0)).1,chordParameter (z+(shift n,0)).2)

theorem retained_cylindrical_central_interior_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) {q : R2} (hq : q ∈ openStrip) {x : Target} (hx : x ∈ Bret) :
    CylindricalSelectedInteriorNeck u σ (fun _ ↦ 0) Bret q x :=
  cylindrical_selected_interior_neck_of_graph_input u σ (fun _ ↦ 0) (K.family.data c) Gmove hq
    (NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
    (retained_cylindrical_neck_confined hQ W s p b K c u σ (fun _ ↦ 0))
    (retained_cylindrical_central_bubble_graph_input hQ W s p b K c u σ
      (isCompact_closedBall q 1)).1 hx

theorem retained_cylindrical_escaping_interior_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw)
    {q : R2} (hq : q ∈ openStrip) {x : Target} (hx : x ∈ Bret) :
    CylindricalSelectedInteriorNeck u σ shift Bret q x :=
  cylindrical_selected_interior_neck_of_graph_input u σ shift (ContinuationData.ofStripData Aret) Gfixed hq
    (NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
    (retained_cylindrical_neck_confined hQ W s p b K c u σ shift)
    (retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c u hProfile
      (isCompact_closedBall q 1)).1 hx

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_neck_euclidean_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_neck_euclidean_embedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_interior_neck_of_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_interior_neck_of_graph_input

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_neck_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_neck_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_interior_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_interior_neck

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_interior_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_interior_neck
