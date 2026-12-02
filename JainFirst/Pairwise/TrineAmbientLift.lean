module

public import JainFirst.Pairwise.TrineGlobalTransport
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import JainFirst.Floer.StripParameterTopology

/-! Continuous angle lifts of actual sphere-valued maps. The source is allowed
to be any simply connected, locally path connected space, including the
compactified strip square. Smoothness is recovered from the proved local
diffeomorphism, rather than supplied as an independent lift condition. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open SphereCylinder Floer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Read one literal sphere factor. -/
def sphereFactor (i : Fin 3) (p : TrineProduct) : UnitSphere :=
  ![p.1,p.2.1,p.2.2] i

theorem continuous_sphereFactor (i : Fin 3) : Continuous (sphereFactor i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

/-- Every sphere coordinate of the full angular image is nonpolar. -/
def fullSphere (i : Fin 3) (p : fullTarget) : Nonpolar :=
  ⟨sphereFactor i p.val, by
    obtain ⟨z,hz⟩ := p.property
    rw [← hz]
    fin_cases i
    · exact (firstAngle z).property
    · exact (secondAngle z).property
    · exact (thirdAngle z).property⟩

theorem continuous_fullSphere (i : Fin 3) : Continuous (fullSphere i) :=
  ((continuous_sphereFactor i).comp continuous_subtype_val).subtype_mk _

/-- The two normal momenta are read from the actual second and third heights. -/
theorem fullSphere_normalDomain (p : fullTarget) :
    ((height (fullSphere 1 p) : ℝ), (height (fullSphere 2 p) : ℝ)) ∈
      TrineAngles.domain := by
  obtain ⟨z,hz⟩ := p.property
  change ((p.val.2.1 : Vec3) 2,(p.val.2.2 : Vec3) 2) ∈ TrineAngles.domain
  rw [← hz]
  change ((coordinates z).2.1.2,(coordinates z).2.2.2) ∈ TrineAngles.domain
  rw [coordinates_apply]
  exact z.property.1

/-- The inverse of the displayed angular-height formulas, before reducing angles. -/
def liftedCoordinates (p : fullTarget) (θ : Fin 3 → ℝ) : Space :=
  let h₁ : ℝ := height (fullSphere 0 p)
  let h₂ : ℝ := height (fullSphere 1 p)
  let h₃ : ℝ := height (fullSphere 2 p)
  ((θ 0,h₁+h₂+h₃),
    ((-h₂,θ 1-θ 0-TrineAngles.X h₂ h₃-2*Real.pi/3),
     (-h₃,θ 2-θ 0-TrineAngles.Y h₂ h₃+2*Real.pi/3)))

theorem liftedCoordinates_mem (p : fullTarget) (θ : Fin 3 → ℝ) :
    liftedCoordinates p θ ∈ ambientDomain := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [liftedCoordinates,momenta_apply,neg_neg] using fullSphere_normalDomain p
  · have h := (height (fullSphere 0 p)).property
    convert h using 1
    dsimp [liftedCoordinates]
    ring
  · simpa only [liftedCoordinates,neg_neg] using (height (fullSphere 1 p)).property
  · simpa only [liftedCoordinates,neg_neg] using (height (fullSphere 2 p)).property

/-- Smooth local angular charts recover any prescribed real lifts of the longitudes. -/
theorem ambientMap_liftedCoordinates (p : fullTarget) (θ : Fin 3 → ℝ)
    (hθ : ∀ i, Circle.exp (θ i)=longitude (fullSphere i p)) :
    ambientMap ⟨liftedCoordinates p θ,liftedCoordinates_mem p θ⟩=p.val := by
  have hp (i : Fin 3) :
      point (height (fullSphere i p)) (Circle.exp (θ i))=sphereFactor i p.val := by
    rw [hθ i]
    exact congrArg Subtype.val (pointNonpolar_height_longitude (fullSphere i p))
  have ha (i : Fin 3) :
      nativeAnglePoint ⟨(θ i,(height (fullSphere i p) : ℝ)),(height (fullSphere i p)).property⟩ =
        sphereFactor i p.val := by
    apply (show nativeAnglePoint ⟨(θ i,(height (fullSphere i p) : ℝ)),
      (height (fullSphere i p)).property⟩ = point (height (fullSphere i p)) (Circle.exp (θ i)) from
      Subtype.ext (angleVector_eq_point (θ i) (height (fullSphere i p)))).trans
    exact hp i
  have hc : coordinates (liftedCoordinates p θ) =
      ((θ 0,(height (fullSphere 0 p) : ℝ)),
       ((θ 1,(height (fullSphere 1 p) : ℝ)),
        (θ 2,(height (fullSphere 2 p) : ℝ)))) := by
    ext <;> simp [coordinates_apply,liftedCoordinates] <;> ring
  have h₁ : firstAngle ⟨liftedCoordinates p θ,liftedCoordinates_mem p θ⟩ =
      ⟨(θ 0,(height (fullSphere 0 p) : ℝ)),(height (fullSphere 0 p)).property⟩ :=
    Subtype.ext (congrArg Prod.fst hc)
  have h₂ : secondAngle ⟨liftedCoordinates p θ,liftedCoordinates_mem p θ⟩ =
      ⟨(θ 1,(height (fullSphere 1 p) : ℝ)),(height (fullSphere 1 p)).property⟩ :=
    Subtype.ext (congrArg (fun z : Space ↦ z.2.1) hc)
  have h₃ : thirdAngle ⟨liftedCoordinates p θ,liftedCoordinates_mem p θ⟩ =
      ⟨(θ 2,(height (fullSphere 2 p) : ℝ)),(height (fullSphere 2 p)).property⟩ :=
    Subtype.ext (congrArg (fun z : Space ↦ z.2.2) hc)
  change (nativeAnglePoint _,(nativeAnglePoint _,nativeAnglePoint _))=p.val
  rw [h₁,h₂,h₃]
  exact Prod.ext (ha 0) (Prod.ext (ha 1) (ha 2))

theorem continuous_liftedCoordinates :
    Continuous (fun p : fullTarget × (Fin 3 → ℝ) ↦ liftedCoordinates p.1 p.2) := by
  have hh (i : Fin 3) : Continuous (fun p : fullTarget ↦ (height (fullSphere i p) : ℝ)) :=
    continuous_subtype_val.comp (continuous_height.comp (continuous_fullSphere i))
  have hX : Continuous (fun p : fullTarget ↦
      TrineAngles.X (height (fullSphere 1 p)) (height (fullSphere 2 p))) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact ((TrineAngles.contDiffAt_X (fullSphere_normalDomain p)).continuousAt).comp
      (f := fun a : fullTarget ↦ ((height (fullSphere 1 a) : ℝ),
        (height (fullSphere 2 a) : ℝ))) (x := p) (((hh 1).prodMk (hh 2)).continuousAt)
  have hY : Continuous (fun p : fullTarget ↦
      TrineAngles.Y (height (fullSphere 1 p)) (height (fullSphere 2 p))) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact ((TrineAngles.contDiffAt_Y (fullSphere_normalDomain p)).continuousAt).comp
      (f := fun a : fullTarget ↦ ((height (fullSphere 1 a) : ℝ),
        (height (fullSphere 2 a) : ℝ))) (x := p) (((hh 1).prodMk (hh 2)).continuousAt)
  have hh' (i : Fin 3) := (hh i).comp (continuous_fst :
    Continuous (Prod.fst : fullTarget × (Fin 3 → ℝ) → fullTarget))
  have hθ (i : Fin 3) : Continuous (fun p : fullTarget × (Fin 3 → ℝ) ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact ((hθ 0).prodMk (((hh' 0).add (hh' 1)).add (hh' 2))).prodMk
    (((hh' 1).neg.prodMk ((((hθ 1).sub (hθ 0)).sub (hX.comp continuous_fst)).sub
      continuous_const)).prodMk
     ((hh' 2).neg.prodMk ((((hθ 2).sub (hθ 0)).sub (hY.comp continuous_fst)).add
      continuous_const)))

/-- An actual lift through the full trine angular map exists for every map
from a simply connected, locally path connected source. -/
theorem exists_ambientMap_lift {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A,fullTarget)) (a₀ : A) :
    ∃ v : C(A,ambientDomain), ∀ a, ambientMap (v a)=(f a).val := by
  have hl (i : Fin 3) : ∃ θ : C(A,ℝ),
      ∀ a, Circle.exp (θ a)=longitude (fullSphere i (f a)) := by
    let g : C(A,Circle) := ⟨fun a ↦ longitude (fullSphere i (f a)),
      continuous_longitude.comp ((continuous_fullSphere i).comp f.continuous)⟩
    obtain ⟨r,hr⟩ := Circle.exp_surjective (g a₀)
    obtain ⟨θ,⟨_,hθ⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ r hr
    exact ⟨θ,fun a ↦ congrFun hθ a⟩
  choose θ hθ using hl
  refine ⟨⟨fun a ↦ ⟨liftedCoordinates (f a) (fun i ↦ θ i a),
      liftedCoordinates_mem (f a) (fun i ↦ θ i a)⟩, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    exact continuous_liftedCoordinates.comp
      (f.continuous.prodMk (continuous_pi (fun i ↦ (θ i).continuous)))
  · intro a
    exact ambientMap_liftedCoordinates (f a) (fun i ↦ θ i a) (fun i ↦ hθ i a)

/-- The compactified strip square has an actual continuous angular lift. -/
theorem exists_square_ambientMap_lift (f : C(ChordInterval × ChordInterval,fullTarget)) :
    ∃ v : C(ChordInterval × ChordInterval,ambientDomain),
      ∀ a, ambientMap (v a)=(f a).val := by
  let : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  let : LocallyPathConnectedSpace ChordInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact exists_ambientMap_lift f (chordStart,chordStart)

/-- A continuous angular lift of a smooth compactified strip is smooth on
its finite closed strip, including both Lagrangian sides. -/
theorem ambientMap_lift_smooth
    (u : C(ChordInterval × ChordInterval,TrineProduct))
    (v : C(ChordInterval × ChordInterval,ambientDomain))
    (hu : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I₃ ∞ (stripMap u) closedStrip)
    (hv : ∀ a, ambientMap (v a)=u a) :
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) IS ∞ (stripMap v) closedStrip := by
  have he : ambientMap ∘ stripMap v = stripMap u := funext fun a ↦ hv _
  have hc : Continuous (stripMap v) :=
    v.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
  apply ContMDiffOn.of_comp_isLocalDiffeomorph ambientMap_localDiffeomorph hc.continuousOn
  rwa [he]

end JainFirst.Pairwise.TrineAmbient
