module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalResidualTransport
public import JainFirst.Pairwise.CobordismFixedBoundarySameFibreResidualProduct
public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData

/-! Transport the same-fibre product calculation into the literal
edge-first ambient, keeping the compact physical residual unchanged. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

open NativeCylindricalEdgeFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (R : Type) [Fintype R]

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (R → UnitSphere)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IR" => (sphereProductModel R)
local notation "IK" => (ModelWithCorners.prod IP IR)
local notation "IE" => (ModelWithCorners.prod (ModelWithCorners.prod Iℂ IP) IR)
local notation "IF" => (ModelWithCorners.prod Iℂ IK)
local notation "Compact" => (Pair × Rest)
local notation "Edge" => ((ℂ × Pair) × Rest)
local notation "Flat" => (ℂ × Compact)

/-- The inverse physical change of coordinates reassociates literal
tangent vectors, rather than choosing an independent product frame. -/
theorem nativeCylindrical_toCompactProduct_symm_derivative
    (p : Flat) (v : TangentSpace IF p) :
    mfderiv IF IE (toCompactProduct R).symm p v = ((v.1,v.2.1),v.2.2) := by
  let a := toCompactProduct R
  have hh := a.mfderiv_apply_mfderiv_symm_apply (by simp) (a.symm p) v
  rw [a.apply_symm_apply] at hh
  change mfderiv IE IF (toCompactProduct R) ((toCompactProduct R).symm p)
    (mfderiv IF IE (toCompactProduct R).symm p v) = v at hh
  rw [toCompactProduct_derivative R] at hh
  exact congrArg (fun q : TangentSpace IF p ↦ ((q.1,q.2.1),q.2.2)) hh

/-- The inverse regrouping exactly intertwines the actual shared
complex structures, on the full cylindrical target. -/
theorem nativeCylindrical_toCompactProduct_symm_intertwines
    {J₀ : SmoothAlmostComplexStructure IK Compact}
    (h₀ : (compactForm R).Compatible J₀) (Q : Fin 3 → StripData (compactForm R))
    (c t : ℝ) (p : Flat) (v : TangentSpace IF p) :
    mfderiv IF IE (toCompactProduct R).symm p
      ((NativeCylindricalSplit.data h₀ Q c).complexStructure.tangentEndomorphism (t,p) v) =
    (data R h₀ Q c).complexStructure.tangentEndomorphism (t,(toCompactProduct R).symm p)
      (mfderiv IF IE (toCompactProduct R).symm p v) := by
  have h₁ := nativeCylindrical_toCompactProduct_symm_derivative R p
    ((NativeCylindricalSplit.data h₀ Q c).complexStructure.tangentEndomorphism (t,p) v)
  have h₂ := nativeCylindrical_toCompactProduct_symm_derivative R p v
  have h₃ := NativeCylindricalSplit.data_block h₀ Q c t p v
  have h₄ := NativeCylindricalEdgeFirst.data_block R h₀ Q c t
    ((p.1,p.2.1),p.2.2) ((v.1,v.2.1),v.2.2)
  rw [h₁, h₂, toCompactProduct_symm_apply, h₃, h₄]

variable {B E W W' : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

local notation "IB" => 𝓘(ℝ, B × (ℂ × E))
local notation "IW" => 𝓘(ℝ, W)
local notation "IW'" => 𝓘(ℝ, W')
local notation "IFW" => 𝓘(ℝ, ℂ × W)
local notation "planar" => (SmoothEmbedding.id (I := Iℂ) (n := ∞) (M := ℂ))

/-- Actual vertical frame of the edge-first product comparison. It is
obtained by applying the original inclusion to the planar identity
frame and the actual compact tube's vertical frame. -/
theorem nativeCylindricalEnd_edgeFirst_productTube_vertical
    (j : SmoothEmbedding IE IW' ∞ Edge W') {Γ : B × E → Compact}
    {z : B} (p : ℂ) (v : ℂ × E)
    (hΓ : MDifferentiableAt 𝓘(ℝ, B × E) IK Γ (z,0)) :
    let Γf (q : B × (ℂ × E)) : Flat := (p+q.2.1, Γ (q.1,q.2.2))
    let g := (toCompactProduct R).symm
    fderiv ℝ ((⇑j) ∘ ((⇑g) ∘ Γf)) (z,0) (0,v) =
      let w := mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2)
      mfderiv IE IW' j ((p,(Γ (z,0)).1),(Γ (z,0)).2) ((v.1,w.1),w.2) := by
  intro Γf g
  let q : B × (ℂ × E) := (z,0)
  let coord (q' : B × (ℂ × E)) : B × E := (q'.1,q'.2.2)
  let plane (q' : B × (ℂ × E)) := p+q'.2.1
  let L : (B × (ℂ × E)) →L[ℝ] B × E :=
    (ContinuousLinearMap.fst ℝ B (ℂ × E)).prod
      ((ContinuousLinearMap.snd ℝ ℂ E).comp (ContinuousLinearMap.snd ℝ B (ℂ × E)))
  have hc : HasFDerivAt coord L q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (p := q)))
  have hd : MDifferentiableAt IB 𝓘(ℝ, B × E) coord q := hc.differentiableAt.mdifferentiableAt
  have hp := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q
    (hasFDerivAt_snd (p := q))).const_add p
  change HasFDerivAt plane _ q at hp
  have hpd : MDifferentiableAt IB Iℂ plane q := hp.differentiableAt.mdifferentiableAt
  have hplane : mfderiv IB Iℂ plane q (0,v) = v.1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ plane q (0,v) = _
    rw [hp.fderiv]
    rfl
  have hcoord : mfderiv IB 𝓘(ℝ, B × E) coord q (0,v) = (0,v.2) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ coord q (0,v) = _
    rw [hc.fderiv]
    rfl
  have hG : MDifferentiableAt IB IK (Γ ∘ coord) q := hΓ.comp q hd
  have hF : MDifferentiableAt IB IF Γf q := hpd.prodMk hG
  have hV : mfderiv IB IF Γf q (0,v) =
      (v.1, mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2)) := by
    change mfderiv IB IF (fun q' ↦ (plane q', (Γ ∘ coord) q')) q (0,v) = _
    rw [mfderiv_prodMk hpd hG]
    change (mfderiv IB Iℂ plane q (0,v), mfderiv IB IK (Γ ∘ coord) q (0,v)) = _
    rw [hplane, mfderiv_comp_apply q hΓ hd, hcoord]
    rfl
  change _ = mfderiv IE IW' j ((p,(Γ (z,0)).1),(Γ (z,0)).2)
    ((v.1,(mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2)).1),
      (mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2)).2)
  have hg := g.contMDiff.mdifferentiableAt (by simp) (x := Γf q)
  have hj := j.contMDiff.mdifferentiableAt (by simp) (x := g (Γf q))
  have hh := mfderiv_comp_apply q hj (hg.comp q hF) (0,v)
  rw [mfderiv_eq_fderiv, mfderiv_comp_apply q hg hF, hV] at hh
  change fderiv ℝ ((⇑j) ∘ ((⇑g) ∘ Γf)) q (0,v) =
    mfderiv IE IW' j (g (Γf q)) (mfderiv IF IE g (Γf q)
      (v.1,mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2))) at hh
  have hg0 : g (Γf q) = ((p,(Γ (z,0)).1),(Γ (z,0)).2) := by
    change (toCompactProduct R).symm (p+(0 : ℂ × E).1,Γ (z,(0 : ℂ × E).2)) = _
    simp
  rw [show mfderiv IF IE g (Γf q)
      (v.1,mfderiv 𝓘(ℝ, B × E) IK Γ (z,0) (0,v.2)) = _ from
        nativeCylindrical_toCompactProduct_symm_derivative R (Γf q) _] at hh
  exact hh.trans (by rw [hg0])

/-- The transported output of a genuine compact tangent vector reads
in the original edge-first inclusion with exactly zero planar part.
In particular, after multiplying by a compact centre frame, no
derivative of an off-target normalization is needed. -/
theorem nativeCylindricalEnd_ambient_transport_compact_tangent
    (i : SmoothEmbedding IK IW ∞ Compact W) (j : SmoothEmbedding IE IW' ∞ Edge W')
    (nf : ℂ × W → Flat) {Uf : Set (ℂ × W)} (hUf : IsOpen Uf)
    (hnf : ContMDiffOn IFW IF ∞ nf Uf)
    (hdomf : MapsTo (cobordismFixedBoundary_prodAmbient planar i) univ Uf)
    (hleftf : LeftInverse nf (cobordismFixedBoundary_prodAmbient planar i))
    (p : ℂ) (x : Compact) (v : TangentSpace IK x) :
    fderiv ℝ ((⇑j) ∘ ((⇑(toCompactProduct R).symm) ∘ nf)) (p,i x)
      (0,mfderiv IK IW i x v) =
    mfderiv IE IW' j ((p,x.1),x.2) ((0,v.1),v.2) := by
  let f := cobordismFixedBoundary_prodAmbient planar i
  let g := (toCompactProduct R).symm
  have hh := embeddedTransport_fderiv_apply_tangent f j nf g g.contMDiff
    hUf hnf hdomf hleftf (p,x) (0,v)
  have he : ⇑f = Prod.map planar i :=
    funext (cobordismFixedBoundary_prodAmbient_apply planar i)
  have hD : mfderiv IF IFW f (p,x) (0,v) = (0,mfderiv IK IW i x v) := by
    rw [he, cobordismFixedBoundary_prodDerivative, map_zero]
  have hVal : f (p,x) = (p,i x) := by
    rw [cobordismFixedBoundary_prodAmbient_apply]
    simp
  rw [hD, hVal] at hh
  have hDg := nativeCylindrical_toCompactProduct_symm_derivative R (p,x) (0,v)
  change fderiv ℝ ((⇑j) ∘ ((⇑g) ∘ nf)) (p,i x) (0,mfderiv IK IW i x v) =
    mfderiv IE IW' j (g (p,x)) (mfderiv IF IE g (p,x) (0,v)) at hh
  rw [show mfderiv IF IE g (p,x) (0,v) = _ from hDg] at hh
  exact hh.trans (by rw [show g (p,x) = ((p,x.1),x.2) from toCompactProduct_symm_apply R (p,x)])

/-- At a zero of a physical comparison on the end plateau, its
edge-first residual derivative is the true transported compact
derivative. The output ambient embedding and normalizer are arbitrary
genuine ones, and need not be product maps. -/
theorem nativeCylindricalEnd_edgeFirst_residual_hasFDerivAt
    {J₀ : SmoothAlmostComplexStructure IK Compact}
    (h₀ : (compactForm R).Compatible J₀) (Q : Fin 3 → StripData (compactForm R))
    {c : ℝ} (hc : 0 < c) (k : Fin 3) {p : ℂ}
    (hp : p ∈ nativeCylindricalEndNeighborhood c k)
    (i : SmoothEmbedding IK IW ∞ Compact W) (j : SmoothEmbedding IE IW' ∞ Edge W')
    (n : W → Compact) (nf : ℂ × W → Flat) (ne : W' → Edge)
    {U : Set W} {Uf : Set (ℂ × W)} {Ue : Set W'}
    (hU : IsOpen U) (hUf : IsOpen Uf) (hUe : IsOpen Ue)
    (hn : ContMDiffOn IW IK ∞ n U) (hnf : ContMDiffOn IFW IF ∞ nf Uf)
    (hne : ContMDiffOn IW' IE ∞ ne Ue)
    (hdom : MapsTo i univ U) (hdomf : MapsTo (cobordismFixedBoundary_prodAmbient planar i) univ Uf)
    (hdome : MapsTo j univ Ue) (hleft : LeftInverse n i)
    (hleftf : LeftInverse nf (cobordismFixedBoundary_prodAmbient planar i))
    (hlefte : LeftInverse ne j)
    {Γ : B × E → Compact} (z s w : B) (t : ℝ)
    (hΓ : ContMDiffAt 𝓘(ℝ, B × E) IK ∞ Γ (z,0))
    (hNear : ∀ᶠ x : ℂ × E in 𝓝 0, ContMDiffAt 𝓘(ℝ, B × E) IK ∞ Γ (z,x.2))
    (D : E →L[ℝ] W)
    (hD : HasFDerivAt (tubeAmbientResidual ((⇑i) ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n (Q k).complexStructure (t,a)) z s w) D 0)
    (hZeroCompact : tubeAmbientResidual ((⇑i) ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n (Q k).complexStructure (t,a)) z s w 0 = 0) :
    let Γf (q : B × (ℂ × E)) : Flat := (p+q.2.1, Γ (q.1,q.2.2))
    let g := (toCompactProduct R).symm
    let H := (⇑j) ∘ ((⇑g) ∘ nf)
    HasFDerivAt (tubeAmbientResidual ((⇑j) ∘ ((⇑g) ∘ Γf))
      (fun a ↦ spatialAmbientStructure j ne (data R h₀ Q c).complexStructure (t,a)) z s w)
      ((fderiv ℝ H (p,i (Γ (z,0)))).comp ((0 : ℂ →L[ℝ] ℂ).prodMap D)) 0 := by
  intro Γf g H
  let f := cobordismFixedBoundary_prodAmbient planar i
  have he : (⇑f) ∘ Γf = constantPlaneProductTube p ((⇑i) ∘ Γ) := by
    funext q
    rw [Function.comp_apply, cobordismFixedBoundary_prodAmbient_apply]
    simp [Γf, constantPlaneProductTube]
  have hVal : f (Γf (z,0)) = (p,i (Γ (z,0))) := by
    rw [cobordismFixedBoundary_prodAmbient_apply]
    simp [Γf]
  have hDf := nativeCylindricalEnd_constantPlane_residual_hasFDerivAt h₀ Q hc k hp
    i n nf hU hUf hn hnf hdom hleft hdomf hleftf z s w t hNear D hD
  have hZero : tubeAmbientResidual (constantPlaneProductTube p ((⇑i) ∘ Γ))
      (fun a ↦ spatialAmbientStructure f nf
        (NativeCylindricalSplit.data h₀ Q c).complexStructure (t,a)) z s w 0 = 0 := by
    have hh := constantPlaneProductTube_ambient_principal_at_time i n nf (Q k).complexStructure
      (NativeCylindricalSplit.data h₀ Q c).complexStructure hU hUf hn hnf
      hdom hleft hdomf hleftf p 0 w t hΓ (by
        intro v
        have hpp : p + (0 : ℂ × E).1 ∈ nativeCylindricalEndNeighborhood c k := by simpa using hp
        simpa only [zero_mul, mul_zero] using NativeCylindricalSplit.data_at_end
          h₀ Q hc k t hpp (Γ (z,(0 : ℂ × E).2)) (0,v))
    have hd : DifferentiableAt ℝ ((⇑i) ∘ Γ) (z,0) :=
      (i.contMDiff.contMDiffAt.comp (z,(0 : E)) hΓ).contDiffAt.differentiableAt (by simp)
    unfold tubeAmbientResidual at hZeroCompact ⊢
    rw [constantPlaneProductTube_fderiv_horizontal hd s,
      constantPlaneProductTube_fderiv_horizontal hd w, hh]
    exact Prod.ext (by simp) hZeroCompact
  rw [← he] at hDf hZero
  have hΓcont (x : ℂ × E) (hx : ContMDiffAt 𝓘(ℝ, B × E) IK ∞ Γ (z,x.2)) :
      ContMDiffAt IB IF ∞ Γf (z,x) := by
    have ha : ContMDiff IB Iℂ ∞ (fun q : B × (ℂ × E) ↦ p+q.2.1) :=
      (contDiff_const.add (contDiff_fst.comp contDiff_snd)).contMDiff
    have hb : ContMDiff IB 𝓘(ℝ, B × E) ∞ (fun q : B × (ℂ × E) ↦ (q.1,q.2.2)) :=
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contMDiff
    exact ha.contMDiffAt.prodMk (hx.comp (z,x) hb.contMDiffAt)
  have hN : ∀ᶠ x : ℂ × E in 𝓝 0, MDifferentiableAt IB IF Γf (z,x) ∧
        ∀ v : TangentSpace IF (Γf (z,x)),
          mfderiv IF IE g (Γf (z,x))
            ((NativeCylindricalSplit.data h₀ Q c).complexStructure.tangentEndomorphism (t,Γf (z,x)) v) =
          (data R h₀ Q c).complexStructure.tangentEndomorphism (t,g (Γf (z,x)))
            (mfderiv IF IE g (Γf (z,x)) v) := by
    filter_upwards [hNear] with x hx
    exact ⟨(hΓcont x hx).mdifferentiableAt (by simp),
      nativeCylindrical_toCompactProduct_symm_intertwines R h₀ Q c t _⟩
  have h := tubeAmbientResidual_embedded_transport_hasFDerivAt f j nf ne g g.contMDiff
    (NativeCylindricalSplit.data h₀ Q c).complexStructure (data R h₀ Q c).complexStructure
    hUf hUe hnf hne hdomf hdome hleftf hlefte z s w t (hΓcont 0 hΓ) hN _ hDf hZero
  rw [hVal] at h
  exact h

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.nativeCylindrical_toCompactProduct_symm_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindrical_toCompactProduct_symm_derivative

/-- info: 'JainFirst.Pairwise.nativeCylindrical_toCompactProduct_symm_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindrical_toCompactProduct_symm_intertwines

/-- info: 'JainFirst.Pairwise.nativeCylindricalEnd_edgeFirst_productTube_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindricalEnd_edgeFirst_productTube_vertical

/-- info: 'JainFirst.Pairwise.nativeCylindricalEnd_ambient_transport_compact_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindricalEnd_ambient_transport_compact_tangent

/-- info: 'JainFirst.Pairwise.nativeCylindricalEnd_edgeFirst_residual_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeCylindricalEnd_edgeFirst_residual_hasFDerivAt
