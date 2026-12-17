module

public import JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
public import JainFirst.Pairwise.TrineKleinHilbertAmbientAction
public import JainFirst.Pairwise.TrineSpatialZeroRegularity
public import JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The actual joint section on the trine spatial chart

The joint coefficients use the original finite features, tube and weighted
state space. Their relative section has the original state derivative and
the derivative of the actual physical residual in its parameter slot.
The geometric coefficient domain is the one constructed with the tube.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

section Joint

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (pair : Λ → StripData trineProductForm) (rParam : Λ)
  {input output : HamiltonianChord (pair rParam) globalTrine globalEquators}
  (u : Strip (pair rParam) input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualPrincipal u.map (pair q.1) q.2
local notation "F" => fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualZeroth u.map (pair q.1) q.2

/-- The actual jointly smooth relative section retains the original state
operator. Its parameter derivative is the weighted physical tube residual,
with the same fixed window in every parameter direction. -/
theorem exists_trineSpatial_jointSection_on
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hH : ∀ b, (pair b).hamiltonian = (pair rParam).hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure))
    (L : ℝ) :
    ∃ hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
    ∃ hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
      ContDiffOn ℝ ∞ (S.spatialRelativeSection background U hU rParam G F hG hF L)
        (S.region ×ˢ (univ : Set Λ)) ∧
      HasFDerivAt
        (fun b ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (b, rParam))
        (S.spatialLinearization background U hU
          (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
          (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) 0 ∧
      ∃ B : Λ →L[ℝ] StripLp (E := Fibre) 4,
        HasFDerivAt
          (fun param ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (0, param))
          B rParam ∧
        ∀ a : Λ, B a =ᵐ[ν] fun w ↦
          (Real.exp (δ * |w.1|) * relativeWindowCutoff L w) •
            fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) rParam a := by
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)) :=
    (contDiffOn_trineSpatialResidualPrincipal_family u.map pair hJ).mono
    (fun q h ↦ ⟨h.1, hDomain h.2⟩)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)) :=
    (contDiffOn_trineSpatialResidualZeroth_family u.map pair (pair rParam) hH hJ).mono
    (fun q h ↦ ⟨h.1, hDomain h.2⟩)
  refine ⟨hG, hF,
    S.spatialRelativeSection_contDiffOn background U hU rParam G F hG hF L hbackground,
    S.spatialRelativeSection_state_at_center background U hU rParam G F hG hF L hbackground, ?_⟩
  obtain ⟨B, hB, hBE⟩ :=
    S.spatialRelativeSection_parameter_at_center background U hU rParam G F hG hF L hbackground
  refine ⟨B, hB, fun a ↦ ?_⟩
  filter_upwards [hBE a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with w hw hwS
  rw [hw]
  have hEq : (fun param ↦ trineSpatialResidualZeroth u.map (pair param) (background w, 0)) =
      fun param ↦ S.pairZerothResidualInFrame (pair param) w 0 := by
    funext param
    rw [hJet w (Ioo_subset_Icc_self hwS)]
    exact trineSpatialResidualZeroth_eq_otherPair u T S hTube (pair param) w hwS 0
      (mem_ball_self S.radius_pos)
      (trineSpatialResidualDomain_mem_of_tube u T S hTube w 0 (mem_ball_self S.radius_pos))
  rw [hEq]

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- The tube constructor supplies the open product coefficient domain for
all parameters at once. This is a geometric property of the original tube,
independent of the varying compatible structure. -/
theorem exists_trineSpatial_jointCoefficientDomain
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hCompact : closure (range background) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures u.map T)) :
    ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ planes,
      ∃ U : Set Jets, IsOpen U ∧
        U ×ˢ ball (0 : Fibre) S.radius ⊆
          trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map ∧
        background ∈ boundedCompositionDomain U ∧
        S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
        ∀ (b : StripW1p δ planes 4) (t : ChordInterval),
          S.map b (chordStart, t) = u.map (chordStart, t) ∧
          S.map b (chordFinish, t) = u.map (chordFinish, t) := by
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_trineSpatialResidualDomain u.map T
  obtain ⟨S, hRad, hTube, hMap, hEnd, _, _⟩ := exists_trineSpatialStripTube u T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  refine ⟨S, U, hU₀.preimage continuous_fst, ?_, ?_, hTube, hMap, hEnd⟩
  · exact fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  · exact fun _ h ↦ hRange (hCompact h)

end Joint

section Hilbert

local notation "Λ" => HilbertParameters
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "Time" => ℝ × TrineProduct
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- The existing symmetric Hilbert family gives an actual completed joint
section whose parameter derivative is the one correlated four-companion
ambient action. The original spatial state derivative is retained. -/
theorem exists_trineKleinHilbert_jointSection_on
    (pair : Λ → StripData trineProductForm) (b₀ : Λ)
    {input output : HamiltonianChord (pair b₀) globalTrine globalEquators}
    (u : Strip (pair b₀) input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hH : ∀ b, (pair b).hamiltonian = (pair b₀).hamiltonian)
    (hJ : JointStripComplexSmooth (fun b ↦ (pair b).complexStructure))
    (C₀ : ∀ q : Time, EndAt q.2)
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (r : ℝ)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    (L : ℝ) :
    let G := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualPrincipal u.map (pair q.1) q.2
    let F := fun q : Λ × (Jets × Fibre) ↦ trineSpatialResidualZeroth u.map (pair q.1) q.2
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    ∃ hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
    ∃ hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)),
      ContDiffOn ℝ ∞ (S.spatialRelativeSection background U hU b₀ G F hG hF L)
        (S.region ×ˢ (univ : Set Λ)) ∧
      HasFDerivAt
        (fun b ↦ S.spatialRelativeSection background U hU b₀ G F hG hF L (b, b₀))
        (S.spatialLinearization background U hU
          (fun x ↦ G (b₀, x)) (fun x ↦ F (b₀, x))
          (contDiffOn_coeff_freeze b₀ hG) (contDiffOn_coeff_freeze b₀ hF)) 0 ∧
      ∃ B : Λ →L[ℝ] StripLp (E := Fibre) 4,
        HasFDerivAt
          (fun param ↦ S.spatialRelativeSection background U hU b₀ G F hG hF L (0, param))
          B b₀ ∧
        ∀ a : Λ, B a =ᵐ[ν] fun w ↦
          let q : Time := (w.2, S.tube (w, 0))
          let C : End := C₀ q + trineKleinHilbertCoefficient K χ (θ b₀) q
          (Real.exp (δ * |w.1|) * relativeWindowCutoff L w) •
            ∑ i : Fin 4, trineKleinHilbertResidualAction (pair b₀) χ S w C i
              (smoothAmbientHilbertMap K (fderiv ℝ θ b₀ a)
                (trineKleinHilbertAmbientCompanion q i)) := by
  obtain ⟨hG, hF, hSmooth, hState, B, hB, hAE⟩ :=
    exists_trineSpatial_jointSection_on pair b₀ u T S hTube background U hU hDomain
      hbackground hJet hH hJ L
  refine ⟨hG, hF, hSmooth, hState, B, hB, fun a ↦ ?_⟩
  filter_upwards [hAE a] with w hw
  rw [hw, fderiv_trineKleinHilbert_pairZerothResidual_ambient_sum
    (pair b₀) C₀ K χ r pair hH hCoeff S w b₀ a]

end Hilbert

end JainFirst.Pairwise.TrineAmbient
