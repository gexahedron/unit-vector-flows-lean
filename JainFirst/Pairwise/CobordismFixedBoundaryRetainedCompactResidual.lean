module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactComparison

/-! The retained compact comparison really has the transported
compact residual derivative, with the original edge-first state order. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

section Reindex

variable {B X Y W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At fixed state, equal local physical readouts give the same ambient residual. -/
theorem tubeAmbientResidual_congr_at
    {F G : B × X → W} {J : W → W →L[ℝ] W} {z : B} {x : X} (s t : B)
    (h : F =ᶠ[nhds (z,x)] G) :
    tubeAmbientResidual F J z s t x = tubeAmbientResidual G J z s t x := by
  unfold tubeAmbientResidual
  rw [h.fderiv_eq (𝕜 := ℝ), h.eq_of_nhds]

/-- A constant bounded change of state coordinates does not change
the horizontal jets at a fixed state. -/
theorem tubeAmbientResidual_stateLinear_eq
    (F : B × Y → W) (J : W → W →L[ℝ] W) (L : X →L[ℝ] Y) (z s t : B) (x : X)
    (hF : DifferentiableAt ℝ F (z,L x)) :
    tubeAmbientResidual (fun p : B × X ↦ F (p.1,L p.2)) J z s t x =
      tubeAmbientResidual F J z s t (L x) := by
  let A := (ContinuousLinearMap.id ℝ B).prodMap L
  have hd := hF.hasFDerivAt.comp (z,x) A.hasFDerivAt
  change HasFDerivAt (fun p : B × X ↦ F (p.1,L p.2)) _ (z,x) at hd
  unfold tubeAmbientResidual
  rw [hd.fderiv]
  simp [A]

end Reindex

variable (D : Type) [Fintype D]
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Compact" => (Pair × (D → UnitSphere))
local notation "Edge" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "IE" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "Vₖ" => ((V₂ × V₂) × (D → V₂))
local notation "Vₑ" => ((ℂ × (V₂ × V₂)) × (D → V₂))
local notation "Wₖ" => ((Vec3 × Vec3) × (D → Vec3))
local notation "Wₑ" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "iₖ" => cobordismFixedBoundary_compactProductInclusion D
local notation "iₑ" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "projC" => cobordismFixedBoundary_compactCentre D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₁ ((UnitSphere × UnitSphere) × (D → UnitSphere))}

variable {u : C(Square, CobordismFixedBoundaryAmbient (D → UnitSphere))}
variable {K : CobordismFixedBoundaryAmbientFrame
  (cobordismFixedBoundary_compactProductInclusion D) (cobordismFixedBoundary_compactCentre D u)}
variable {F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u}
variable (T : CobordismFixedBoundaryCompactTube
  (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
  (cobordismFixedBoundary_compactProductInclusion D) j₀ j₁
  (cobordismFixedBoundary_compactCentre D u) K.matrix)


omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

open NativeCylindricalEdgeFirst

local notation "IF" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) IK)
local notation "Flat" => (ℂ × Compact)
local notation "planar" => (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))

/-- The actual comparison readout derivative equals the compact derivative
transported into the original edge-first normalizer, with a zero planar
component. The original source reindexing is explicit. -/
theorem retainedCompactComparisonReadout_nativeResidual_hasFDerivAt
    {J₀ : SmoothAlmostComplexStructure IK Compact}
    (h₀ : (compactForm D).Compatible J₀) (Q : Fin 3 → StripData (compactForm D))
    {d : ℝ} (hd : 0 < d) (k : Fin 3) {c : ℂ}
    (hc : c ∈ nativeCylindricalEndNeighborhood d k)
    (n : Wₖ → Compact) (nf : ℂ × Wₖ → Flat) (ne : Wₑ → Edge)
    {O : Set Wₖ} {Of : Set (ℂ × Wₖ)} {Oe : Set Wₑ}
    (hO : IsOpen O) (hOf : IsOpen Of) (hOe : IsOpen Oe)
    (hn : ContMDiffOn 𝓘(ℝ, Wₖ) IK ∞ n O)
    (hnf : ContMDiffOn 𝓘(ℝ, ℂ × Wₖ) IF ∞ nf Of)
    (hne : ContMDiffOn 𝓘(ℝ, Wₑ) IE ∞ ne Oe)
    (hdom : MapsTo iₖ univ O)
    (hdomf : MapsTo (cobordismFixedBoundary_prodAmbient planar iₖ) univ Of)
    (hdome : MapsTo iₑ univ Oe)
    (hleft : LeftInverse n iₖ) (hleftf : LeftInverse nf (cobordismFixedBoundary_prodAmbient planar iₖ))
    (hlefte : LeftInverse ne iₑ)
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (z : Point) (hz : z ∈ openStrip) (s t : Point) (τ : ℝ)
    (M : Vₖ →L[ℝ] Wₖ)
    (hM : HasFDerivAt (tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (τ,a)) z s t) M 0)
    (hZero : tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (τ,a)) z s t 0 = 0) :
    let H := ⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ nf)
    let L := (ContinuousLinearEquiv.prodAssoc ℝ ℂ (V₂ × V₂) (D → V₂)).toContinuousLinearMap
    HasFDerivAt (tubeAmbientResidual (retainedCompactComparisonReadout D T c)
      (fun a ↦ spatialAmbientStructure iₑ ne (data D h₀ Q d).complexStructure (τ,a)) z s t)
      (((fderiv ℝ H (c,iₖ (projC u (stripParameter z.1,chordParameter z.2)))).comp
        ((0 : ℂ →L[ℝ] ℂ).prodMap M)).comp L) 0 := by
  intro H L
  let Γ := retainedCompactPhysicalTube D T
  let Φ (b : Point × (ℂ × Vₖ)) : Flat := (c+b.2.1,Γ (b.1,b.2.2))
  let Ψ := ⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ Φ)
  let J := fun a ↦ spatialAmbientStructure iₑ ne (data D h₀ Q d).complexStructure (τ,a)
  have hΓ := retainedCompactPhysicalTube_smooth D T hu z hz 0 (mem_ball_self T.radius_pos)
  have hVed : ∀ᶠ v : ℂ × Vₖ in 𝓝 0, v.2 ∈ ball (0 : Vₖ) T.radius := by
    apply continuous_snd.continuousAt
    exact isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)
  have hNear : ∀ᶠ v : ℂ × Vₖ in 𝓝 0,
      ContMDiffAt 𝓘(ℝ, Point × Vₖ) IK ∞ Γ (z,v.2) :=
    hVed.mono (fun v hv ↦ retainedCompactPhysicalTube_smooth D T hu z hz v.2 hv)
  have hD := nativeCylindricalEnd_edgeFirst_residual_hasFDerivAt D h₀ Q hd k hc iₖ iₑ
    n nf ne hO hOf hOe hn hnf hne hdom hdomf hdome hleft hleftf hlefte z s t τ hΓ hNear M hM hZero
  have hΓ₀ : Γ (z,0) = projC u (stripParameter z.1,chordParameter z.2) :=
    T.center_eq _
  change HasFDerivAt (tubeAmbientResidual Ψ J z s t)
    ((fderiv ℝ H (c,iₖ (Γ (z,0)))).comp ((0 : ℂ →L[ℝ] ℂ).prodMap M)) 0 at hD
  rw [hΓ₀] at hD
  have hD' := hD.comp (0 : Vₑ) L.hasFDerivAt
  apply hD'.congr_of_eventuallyEq
  have hVe : ∀ᶠ v : Vₑ in 𝓝 0, (L v).2 ∈ ball (0 : Vₖ) T.radius := by
    have hh : ContinuousAt (fun v : Vₑ ↦ (L v).2) 0 := (continuous_snd.comp L.continuous).continuousAt
    apply hh
    simpa only [map_zero, Prod.snd_zero] using isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)
  filter_upwards [hVe] with x hx
  have hLocal : retainedCompactComparisonReadout D T c =ᶠ[𝓝 (z,x)]
      (fun b : Point × Vₑ ↦ Ψ (b.1,L b.2)) := by
    have hh : IsOpen {b : Point × Vₑ | (L b.2).2 ∈ ball (0 : Vₖ) T.radius} :=
      isOpen_ball.preimage (continuous_snd.comp (L.continuous.comp continuous_snd))
    filter_upwards [hh.mem_nhds hx] with b hb
    have h := retainedCompactComparisonReadout_embedded D T c b.1 b.2
      (show (b.2.1.2,b.2.2) ∈ ball (0 : Vₖ) T.radius from hb)
    change _ = _ at h
    simpa [Ψ, Φ, Γ, retainedCompactPhysicalTube, L, toCompactProduct_symm_apply] using h
  have hΓx := retainedCompactPhysicalTube_smooth D T hu z hz _ hx
  change ContMDiffAt 𝓘(ℝ, Point × Vₖ) IK ∞ Γ (z,(L x).2) at hΓx
  have hΦ : ContMDiffAt 𝓘(ℝ, Point × (ℂ × Vₖ)) IF ∞ Φ (z,L x) := by
    have hC : ContMDiff 𝓘(ℝ, Point × (ℂ × Vₖ)) 𝓘(ℝ, Point × Vₖ) ∞
      (fun a : Point × (ℂ × Vₖ) ↦ (a.1,a.2.2)) :=
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contMDiff
    have hP : ContMDiff 𝓘(ℝ, Point × (ℂ × Vₖ)) 𝓘(ℝ, ℂ) ∞
      (fun a : Point × (ℂ × Vₖ) ↦ c+a.2.1) :=
      (contDiff_const.add (contDiff_fst.comp contDiff_snd)).contMDiff
    have hh : ContMDiffAt 𝓘(ℝ, Point × (ℂ × Vₖ)) IK ∞
        (Γ ∘ (fun a : Point × (ℂ × Vₖ) ↦ (a.1,a.2.2))) (z,L x) :=
      hΓx.comp (z,L x) hC.contMDiffAt
    change ContMDiffAt 𝓘(ℝ, Point × (ℂ × Vₖ)) IF ∞
      (fun a ↦ (c+a.2.1, (Γ ∘ (fun b : Point × (ℂ × Vₖ) ↦ (b.1,b.2.2))) a)) (z,L x)
    exact hP.contMDiffAt.prodMk hh
  have hΨ : DifferentiableAt ℝ Ψ (z,L x) := by
    have hh := (toCompactProduct D).symm.contMDiff.contMDiffAt.comp (z,L x) hΦ
    exact ((iₑ).contMDiff.contMDiffAt.comp (z,L x) hh).contDiffAt.differentiableAt (by simp)
  exact (tubeAmbientResidual_congr_at s t hLocal).trans (tubeAmbientResidual_stateLinear_eq Ψ J L z s t x hΨ)

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_congr_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_congr_at

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_stateLinear_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_stateLinear_eq

/-- info: 'JainFirst.Pairwise.retainedCompactComparisonReadout_nativeResidual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactComparisonReadout_nativeResidual_hasFDerivAt
