module

public import JainFirst.Pairwise.CobordismFixedBoundaryAffineCentreResidual
public import JainFirst.Pairwise.NativeCylindricalSplitData

/-! The zeroth-order residual along a constant-planar centre reduces to
the compact readout. The complex structure need only respect the actual
horizontal time vector of the comparison tube, not all ambient vectors. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {B P E W : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Comparison with the constant planar centre and unaltered planar
vertical frame. The compact tube is retained literally. -/
def constantPlaneProductTube (p : P) (Ψ : B × E → W)
    (q : B × (P × E)) : P × W :=
  (p + q.2.1, Ψ (q.1,q.2.2))

theorem constantPlaneProductTube_contDiffAt
    {p : P} {Ψ : B × E → W} {z : B} (h : ContDiffAt ℝ ∞ Ψ (z,0)) :
    ContDiffAt ℝ ∞ (constantPlaneProductTube p Ψ) (z,0) :=
  (contDiffAt_const.add (contDiff_fst.comp contDiff_snd).contDiffAt).prodMk
    (h.comp (z,(0 : P × E)) (contDiff_fst.prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffAt)

/-- In the flattened planar coordinates the base derivatives are
exactly those of the compact tube, at every nearby state. -/
theorem constantPlaneProductTube_fderiv_horizontal
    {p : P} {Ψ : B × E → W} {z : B} {x : P × E}
    (h : DifferentiableAt ℝ Ψ (z,x.2)) (w : B) :
    fderiv ℝ (constantPlaneProductTube p Ψ) (z,x) (w,0) =
      (0, fderiv ℝ Ψ (z,x.2) (w,0)) := by
  let q : B × (P × E) := (z,x)
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hp := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).comp q hb).const_add p
  have hc := ha.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).comp q hb)
  have hd := hp.prodMk (h.hasFDerivAt.comp q hc)
  change HasFDerivAt (constantPlaneProductTube p Ψ) _ (z,x) at hd
  rw [hd.fderiv]
  simp

/-- The state variation of the original compact time jet is the only
zeroth-order variation in a product comparison at a constant planar
centre. The displayed equality of the principal action is only on
these time jets: no off-manifold split extension is assumed. -/
theorem constantPlaneProductTube_residual_hasFDerivAt
    {p : P} {Ψ : B × E → W}
    {J : P × W → (P × W) →L[ℝ] (P × W)}
    {K : W → W →L[ℝ] W} {z : B} (s t : B) {D : E →L[ℝ] W}
    (hΨ : ∀ᶠ x : P × E in 𝓝 0, DifferentiableAt ℝ Ψ (z,x.2))
    (hJ : ∀ᶠ x : P × E in 𝓝 0,
      J (constantPlaneProductTube p Ψ (z,x)) (0, fderiv ℝ Ψ (z,x.2) (t,0)) =
        (0, K (Ψ (z,x.2)) (fderiv ℝ Ψ (z,x.2) (t,0))))
    (hD : HasFDerivAt (tubeAmbientResidual Ψ K z s t) D 0) :
    HasFDerivAt (tubeAmbientResidual (constantPlaneProductTube p Ψ) J z s t)
      ((0 : P →L[ℝ] P).prodMap D) 0 := by
  have he : (fun x : P × E ↦ (0, tubeAmbientResidual Ψ K z s t x.2)) =ᶠ[𝓝 0]
      tubeAmbientResidual (constantPlaneProductTube p Ψ) J z s t := by
    filter_upwards [hΨ,hJ] with x hx hK
    unfold tubeAmbientResidual
    rw [constantPlaneProductTube_fderiv_horizontal hx,
      constantPlaneProductTube_fderiv_horizontal hx, hK]
    simp
  have hs := hD.comp (0 : P × E) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : P × E)))
  have hh := (hasFDerivAt_const (𝕜 := ℝ) (0 : P) (0 : P × E)).prodMk hs
  have hd : (0 : (P × E) →L[ℝ] P).prod
      (D.comp (ContinuousLinearMap.snd ℝ P E)) = (0 : P →L[ℝ] P).prodMap D := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [hd] at hh
  exact hh.congr_of_eventuallyEq he.symm

section NativeProduct
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]

variable {V H N : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "IP" => 𝓘(ℝ, P)
local notation "IW" => 𝓘(ℝ, W)
local notation "IProd" => ModelWithCorners.prod IP I
local notation "EProd" => 𝓘(ℝ, P × W)
local notation "planeInclusion" => (SmoothEmbedding.id (I := IP) (n := ∞) (M := P))

/-- The sole principal action needed in the affine comparison follows
from native tangent splitting at the actual compact time jet.
The ambient normalizations can be different off their embedded targets. -/
theorem constantPlaneProductTube_ambient_principal_at_time
    (embed : SmoothEmbedding I IW ∞ N W)
    (norm : W → N) (prodNorm : P × W → P × N)
    (K : ContMDiffAlmostComplexStructureFamily I N 𝓘(ℝ) ℝ ⊤)
    (J : ContMDiffAlmostComplexStructureFamily IProd (P × N) 𝓘(ℝ) ℝ ⊤)
    {U : Set W} {U' : Set (P × W)} (hU : IsOpen U) (hU' : IsOpen U')
    (hN : ContMDiffOn IW I ∞ norm U)
    (hN' : ContMDiffOn EProd IProd ∞ prodNorm U')
    (hDom : MapsTo embed univ U) (hLeft : LeftInverse norm embed)
    (hDom' : MapsTo (cobordismFixedBoundary_prodAmbient planeInclusion embed) univ U')
    (hLeft' : LeftInverse prodNorm (cobordismFixedBoundary_prodAmbient planeInclusion embed))
    {Γ : B × E → N} {z : B} (p : P) (x : P × E) (w : B) (t : ℝ)
    (hΓ : ContMDiffAt 𝓘(ℝ, B × E) I ∞ Γ (z,x.2))
    (hSplit : ∀ v : TangentSpace I (Γ (z,x.2)),
      J.tangentEndomorphism (t,(p+x.1,Γ (z,x.2))) (0,v) =
        (0,K.tangentEndomorphism (t,Γ (z,x.2)) v)) :
    let Ψ := (⇑embed) ∘ Γ
    let i := cobordismFixedBoundary_prodAmbient planeInclusion embed
    spatialAmbientStructure i prodNorm J (t,constantPlaneProductTube p Ψ (z,x))
      (0,fderiv ℝ Ψ (z,x.2) (w,0)) =
    (0,spatialAmbientStructure embed norm K (t,Ψ (z,x.2))
      (fderiv ℝ Ψ (z,x.2) (w,0))) := by
  intro Ψ i
  let y := Γ (z,x.2)
  let v : TangentSpace I y := mfderiv 𝓘(ℝ, B × E) I Γ (z,x.2) (w,0)
  have he : fderiv ℝ Ψ (z,x.2) (w,0) = mfderiv I IW embed y v := by
    have h := mfderiv_comp (z,x.2) (embed.contMDiff.mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun L : (B × E) →L[ℝ] W ↦ L (w,0)) h
  have ha (u : TangentSpace I y) :
      mfderiv IProd EProd i (p+x.1,y) (0,u) = (0,mfderiv I IW embed y u) := by
    have h := cobordismFixedBoundary_prodDerivative planeInclusion embed (p+x.1,y) (0,u)
    have hcoe : ⇑i = Prod.map planeInclusion embed := by
      funext a
      exact cobordismFixedBoundary_prodAmbient_apply planeInclusion embed a
    rw [hcoe, h, map_zero]
  have hi : constantPlaneProductTube p Ψ (z,x) = i (p+x.1,y) := by
    unfold constantPlaneProductTube
    rw [cobordismFixedBoundary_prodAmbient_apply]
    simp [Ψ, y]
  change spatialAmbientStructure i prodNorm J (t,constantPlaneProductTube p Ψ (z,x))
      (0,fderiv ℝ Ψ (z,x.2) (w,0)) =
    (0,spatialAmbientStructure embed norm K (t,embed y) (fderiv ℝ Ψ (z,x.2) (w,0)))
  rw [hi, he, ← ha v,
    spatialAmbientStructure_apply_inclusion i prodNorm J hU' i.contMDiff hN' hDom' hLeft',
    hSplit v, ha,
    spatialAmbientStructure_apply_inclusion embed norm K hU embed.contMDiff hN hDom hLeft]

/-- On a true end plateau of the actual shared cylindrical datum,
the unprojected zeroth-order operator of a product comparison
is precisely the compact residual derivative and zero in the plane.
Only local smoothness of the genuine compact physical tube is used. -/
theorem nativeCylindricalEnd_constantPlane_residual_hasFDerivAt
    [FiniteDimensional ℝ V]
    {σ : SmoothTwoForm I N} {J₀ : SmoothAlmostComplexStructure I N}
    (h₀ : σ.Compatible J₀) (Q : Fin 3 → StripData σ)
    {c : ℝ} (hc : 0 < c) (k : Fin 3)
    {p : ℂ} (hp : p ∈ nativeCylindricalEndNeighborhood c k)
    (embed : SmoothEmbedding I IW ∞ N W)
    (norm : W → N) (prodNorm : ℂ × W → ℂ × N)
    {U : Set W} {U' : Set (ℂ × W)} (hU : IsOpen U) (hU' : IsOpen U')
    (hN : ContMDiffOn IW I ∞ norm U)
    (hN' : ContMDiffOn 𝓘(ℝ, ℂ × W) (ModelWithCorners.prod 𝓘(ℝ, ℂ) I) ∞ prodNorm U')
    (hDom : MapsTo embed univ U) (hLeft : LeftInverse norm embed)
    (hDom' : MapsTo (cobordismFixedBoundary_prodAmbient
      (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)) embed) univ U')
    (hLeft' : LeftInverse prodNorm (cobordismFixedBoundary_prodAmbient
      (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)) embed))
    {Γ : B × E → N} (z s w : B) (t : ℝ)
    (hΓ : ∀ᶠ x : ℂ × E in 𝓝 0,
      ContMDiffAt 𝓘(ℝ, B × E) I ∞ Γ (z,x.2))
    (D : E →L[ℝ] W)
    (hD : HasFDerivAt (tubeAmbientResidual ((⇑embed) ∘ Γ)
      (fun a ↦ spatialAmbientStructure embed norm (Q k).complexStructure (t,a)) z s w) D 0) :
    let i := cobordismFixedBoundary_prodAmbient
      (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)) embed
    HasFDerivAt (tubeAmbientResidual (constantPlaneProductTube p ((⇑embed) ∘ Γ))
      (fun a ↦ spatialAmbientStructure i prodNorm
        (NativeCylindricalSplit.data h₀ Q c).complexStructure (t,a)) z s w)
      ((0 : ℂ →L[ℝ] ℂ).prodMap D) 0 := by
  intro i
  apply constantPlaneProductTube_residual_hasFDerivAt s w _ _ hD
  · filter_upwards [hΓ] with x hx
    exact (embed.contMDiff.contMDiffAt.comp (z,x.2) hx).contDiffAt.differentiableAt (by simp)
  · have hOpen : IsOpen (nativeCylindricalEndNeighborhood c k) :=
      isOpen_nativeCylindricalEndNeighborhood c k
    have hStay : ∀ᶠ x : ℂ × E in 𝓝 0, p+x.1 ∈ nativeCylindricalEndNeighborhood c k := by
      have hh : ContinuousAt (fun x : ℂ × E ↦ p+x.1) 0 :=
        (continuous_const.add continuous_fst).continuousAt
      apply hh
      simpa only [Prod.fst_zero, add_zero] using hOpen.mem_nhds hp
    filter_upwards [hΓ,hStay] with x hx hxP
    apply constantPlaneProductTube_ambient_principal_at_time embed norm prodNorm
      (Q k).complexStructure (NativeCylindricalSplit.data h₀ Q c).complexStructure
      hU hU' hN hN' hDom hLeft hDom' hLeft' p x w t hx
    intro v
    rw [NativeCylindricalSplit.data_at_end h₀ Q hc k t hxP]
    simp

end NativeProduct

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.constantPlaneProductTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.constantPlaneProductTube

/-- info: 'JainFirst.Pairwise.constantPlaneProductTube_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.constantPlaneProductTube_contDiffAt

/-- info: 'JainFirst.Pairwise.constantPlaneProductTube_fderiv_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.constantPlaneProductTube_fderiv_horizontal

/-- info: 'JainFirst.Pairwise.constantPlaneProductTube_residual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.constantPlaneProductTube_residual_hasFDerivAt

/-- info: 'JainFirst.Pairwise.constantPlaneProductTube_ambient_principal_at_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.constantPlaneProductTube_ambient_principal_at_time

/-- info: 'JainFirst.Pairwise.nativeCylindricalEnd_constantPlane_residual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindricalEnd_constantPlane_residual_hasFDerivAt
