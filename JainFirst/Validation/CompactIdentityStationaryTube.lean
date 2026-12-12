module

public import JainFirst.Validation.CompactIdentityStationaryFrame
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationSectionRetainTube
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Restrict the actual stationary supplied compact tube to its clock line.
Its smooth readout, fibre derivative, and both exact rail constraints are
unchanged. This is an auxiliary symbol chart of the same physical zero,
not a replacement compact joint section. Compiler not run. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationIdentityFace Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityTubeFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}


variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
  (K : FixedSphereProductReadoutGeometry P.reference)
  (hMap : ∀ q : Square, u.map q = input.val q.2)

local notation "F" => K.ambientFrame
local notation "G" => compactIdentity_clockFrozenFrame P K hMap
local notation "T" => K.physicalCompactTube

/-- The frozen chart uses the same finite readout at the exact retained
longitudinal anchor and the same radius. No independent tube is selected. -/
def compactIdentity_clockFrozenCompactTube :
    CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map G.matrix := by
  let p (q : Square) : Square := (stripParameter 0,q.2)
  have hc : Continuous p := continuous_const.prodMk continuous_snd
  have he (q : Square) : u.map (p q) = u.map q := (hMap _).trans (hMap q).symm
  have hFeat (q : Square) :
      cobordismFixedBoundaryFeature incl u.map G.matrix q =
        cobordismFixedBoundaryFeature incl u.map F.matrix (p q) := by
    change (q.2.val, incl (u.map q), F.matrix (p q)) =
      (q.2.val, incl (u.map (p q)), F.matrix (p q))
    rw [he]
  refine {
    radius := T.radius
    radius_pos := T.radius_pos
    tube := fun x ↦ T.tube (p x.1,x.2)
    smoothReadout := T.smoothReadout
    readout_smooth := T.readout_smooth
    tube_continuous := T.tube_continuous.comp
      (((hc.comp continuous_fst).prodMk continuous_snd).continuousOn)
      (fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
    fiber_smooth := fun q ↦ T.fiber_smooth (p q)
    physical_smooth := ?_
    center_eq := fun q ↦ (T.center_eq (p q)).trans (he q)
    exact_readout := fun q v hv ↦ by
      rw [hFeat]; exact T.exact_readout (p q) v hv
    center_deriv := fun q ↦ by
      rw [hFeat]; exact T.center_deriv (p q)
    fiber_injective := fun q ↦ T.fiber_injective (p q)
    readout_deriv_injective := fun q v hv ↦ by
      rw [hFeat]; exact T.readout_deriv_injective (p q) v hv
    lower_exact := ?_
    upper_exact := ?_ }
  · intro _ _
    let reindex (x : Point × Fibre) : Point × Fibre := (((0 : ℝ),x.1.2),x.2)
    have hg : ContDiff ℝ ∞ reindex :=
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
    exact (T.physical_smooth F.matrix_smooth u.smooth).comp
      hg.contDiffOn.contMDiffOn (fun _ hx ↦ hx)
  · intro s v hv x hx hV
    exact T.lower_exact (stripParameter 0) v hv x (hx.trans (he (s,chordStart)).symm) hV
  · intro s v hv x hx hV
    exact T.upper_exact (stripParameter 0) v hv x (hx.trans (he (s,chordFinish)).symm) hV

/-- The literal rail planes of the clock frame are independent of
longitudinal position and are exactly the original anchor planes. The
chosen preimages in either embedded brane agree by physical injectivity. -/
theorem compactIdentity_clockFrozenPlanes_eq_original_anchor (side : Bool) (s : ℝ) :
    cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame u.atLower u.atUpper side s =
      P.reference.planes side 0 := by
  rw [K.planes_eq_original]
  cases side
  · have h₀ : (u.atLower (stripParameter s)).choose =
        (u.atLower (stripParameter 0)).choose :=
      j₀.isSmoothEmbedding.isEmbedding.injective
        ((u.atLower (stripParameter s)).choose_spec.trans
          ((hMap (stripParameter s,chordStart)).trans
            ((hMap (stripParameter 0,chordStart)).symm.trans
              (u.atLower (stripParameter 0)).choose_spec.symm)))
    simp [cobordismFixedBoundaryTracePlanes, h₀, compactIdentity_clockFrozenFrame]
  · have h₁ : (u.atUpper (stripParameter s)).choose =
        (u.atUpper (stripParameter 0)).choose :=
      j₁.isSmoothEmbedding.isEmbedding.injective
        ((u.atUpper (stripParameter s)).choose_spec.trans
          ((hMap (stripParameter s,chordFinish)).trans
            ((hMap (stripParameter 0,chordFinish)).symm.trans
              (u.atUpper (stripParameter 0)).choose_spec.symm)))
    simp [cobordismFixedBoundaryTracePlanes, h₁, compactIdentity_clockFrozenFrame]

/-- The clock tube has a comparison view on the very same growing
completed norm, with the original stationary physical map and both
literal frozen planes. No new relative section or regularity is selected. -/
theorem exists_compactIdentity_clockFrozenWeightedTube (hδ : 0 ≤ δ) :
    let T' := compactIdentity_clockFrozenCompactTube P K hMap
    let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame u.atLower u.atUpper
    ∃ S' : SpatialStripTube Model (M := Target) δ planes,
      S'.compactTube = T'.tube ∧ S'.radius = T'.radius ∧ S'.map 0 = u.map ∧
      ∀ w a (h0 : (0 : Fibre) ∈ ball 0 S'.radius),
        ((S'.tube_frame w 0 h0).symm a : Fibre) =
          (G.frame (stripParameter w.1,chordParameter w.2) a : Fibre) := by
  dsimp only
  let T' := compactIdentity_clockFrozenCompactTube P K hMap
  obtain ⟨S', hT', hR, hM, hFrame, _, _⟩ :=
    NativeSelectedContinuationSection.exists_nativeContinuationWeightedTube_retainingCompact
      incl j₀ j₁ u.map G.matrix G.frame G.matrix_eq u.atLower u.atUpper u.smooth
      G.matrix_smooth T' T'.radius T'.radius_pos le_rfl δ hδ
  exact ⟨S',hT',hR,hM,hFrame⟩

end JainFirst.Unconditional.CompactIdentityFace
