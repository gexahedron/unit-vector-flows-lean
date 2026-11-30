module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseFrames
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseFrames
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereMorseExclusion
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-! The affine equation of every three-row projective incidence for the
selected ordinary Morse frames. The incidence has one actual point, every
further distinct row is nonzero there, and its normal coordinates are the
three standard coordinate functions of a genuine smooth chart. -/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "RP3" => ℙ ℝ (Fin 4 → ℝ)

/-- The three defining homogeneous coordinates vanish at the point. -/
def VanishingRows (t : ℝ) (h : IndependentFrames t) (s : Fin 3 ↪ FrameRow) (p : RP3) : Prop :=
  ∀ j : Fin 3, frameModels t h (s j).1 p ∉ affineOpen (s j).2

variable (t : ℝ) (h : IndependentFrames t)

private def withAnchor (s : Fin 3 ↪ FrameRow) (r : FrameRow) (hr : r ∉ range s) :
    Fin 4 ↪ FrameRow where
  toFun := Fin.cons r s
  inj' i j := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j ↦ ?_) j
      intro e
      exact (hr ⟨j, e.symm⟩).elim
    · refine Fin.cases (fun e ↦ (hr ⟨i, e⟩).elim)
        (fun j e ↦ congrArg Fin.succ (s.injective e)) j

/-- The actual smooth homogeneous coordinate change using the anchor and
the three constraint rows. -/
def flagCoordinates (s : Fin 3 ↪ FrameRow) (r : FrameRow) (hr : r ∉ range s) :
    ProjectiveDiffeomorph :=
  mapDiffeomorph (rowEquiv t h (withAnchor s r hr)) ∞

private theorem row_coordinate_mem_iff (σ : Fin 4 ↪ FrameRow) (p : RP3) (j : Fin 4) :
    mapDiffeomorph (rowEquiv t h σ) ∞ p ∈ affineOpen j ↔
      frameModels t h (σ j).1 p ∈ affineOpen (σ j).2 := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [frameModels, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff, LinearEquiv.coe_coe]
    rw [rowEquiv_apply_eq_model]

theorem flagCoordinates_mem_anchor_iff (s : Fin 3 ↪ FrameRow) (r : FrameRow)
    (hr : r ∉ range s) (p : RP3) :
    flagCoordinates t h s r hr p ∈ affineOpen 0 ↔
      frameModels t h r.1 p ∈ affineOpen r.2 :=
  row_coordinate_mem_iff t h (withAnchor s r hr) p 0

private theorem flagCoordinates_mem_row_iff (s : Fin 3 ↪ FrameRow) (r : FrameRow)
    (hr : r ∉ range s) (p : RP3) (j : Fin 3) :
    flagCoordinates t h s r hr p ∈ affineOpen j.succ ↔
      frameModels t h (s j).1 p ∈ affineOpen (s j).2 :=
  row_coordinate_mem_iff t h (withAnchor s r hr) p j.succ

/-- A fourth independent row cannot vanish where the three constraints
already hold. This applies at every point of the actual projective line space. -/
theorem mem_affineOpen_of_vanishingRows (s : Fin 3 ↪ FrameRow) (r : FrameRow)
    (hr : r ∉ range s) {p : RP3} (hp : VanishingRows t h s p) :
    frameModels t h r.1 p ∈ affineOpen r.2 := by
  apply (flagCoordinates_mem_anchor_iff t h s r hr p).mp
  obtain ⟨j, hj⟩ := exists_mem_affineOpen (flagCoordinates t h s r hr p)
  refine Fin.cases (fun h₀ ↦ h₀) (fun k hk ↦ False.elim ?_) j hj
  exact hp k ((flagCoordinates_mem_row_iff t h s r hr p k).mp hk)

/-- The constraints are precisely the zero coordinate functions on the
actual affine chart of the smooth homogeneous coordinate change. -/
theorem row_constraint_iff_affine_zero (s : Fin 3 ↪ FrameRow) (r : FrameRow)
    (hr : r ∉ range s) {p : RP3} (hp : flagCoordinates t h s r hr p ∈ affineOpen 0)
    (j : Fin 3) :
    frameModels t h (s j).1 p ∉ affineOpen (s j).2 ↔
      affineChart 0 (flagCoordinates t h s r hr p) j = 0 := by
  rw [affineChart_zero_iff_not_mem_affineOpen 0 hp j, Fin.zero_succAbove,
    flagCoordinates_mem_row_iff]

/-- The exact line satisfying three independent homogeneous equations. -/
theorem existsUnique_vanishingRows (s : Fin 3 ↪ FrameRow) (r : FrameRow) (hr : r ∉ range s) :
    ∃! p : RP3, VanishingRows t h s p := by
  let e := flagCoordinates t h s r hr
  let p := e.symm (coordinateLine 0)
  have he : e p = coordinateLine 0 := e.apply_symm_apply _
  have hp : e p ∈ affineOpen 0 := by rw [he]; simp [coordinateLine]
  have hcoord : affineChart 0 (e p) = 0 := by
    rw [he]
    funext j
    simp [coordinateLine, affineChart_mk]
  refine ⟨p, fun j ↦ (row_constraint_iff_affine_zero t h s r hr hp j).mpr (congrFun hcoord j), ?_⟩
  intro q hq
  have hq₀ : e q ∈ affineOpen 0 := (flagCoordinates_mem_anchor_iff t h s r hr q).mpr
    (mem_affineOpen_of_vanishingRows t h s r hr hq)
  apply e.injective
  apply (affineChart (K := ℝ) (0 : Fin 4)).injOn (by simpa using hq₀) (by simpa using hp)
  change affineChart 0 (e q) = affineChart 0 (e p)
  rw [hcoord]
  funext j
  exact (row_constraint_iff_affine_zero t h s r hr hq₀ j).mp (hq j)

private def minimumRows (a : Fin 3) : Fin 3 ↪ FrameRow where
  toFun j := (a, j.succ)
  inj' _ _ hij := Fin.succ_injective _ (congrArg Prod.snd hij)

private theorem minimum_vanishingRows (a : Fin 3) :
    VanishingRows t h (minimumRows a) ((frameModels t h a).symm (coordinateLine 0)) := by
  intro j
  change frameModels t h a ((frameModels t h a).symm (coordinateLine 0)) ∉ affineOpen j.succ
  rw [Diffeomorph.apply_symm_apply]
  simp [coordinateLine]

/-- The same ordinary frames that give all the pure Y incidences satisfy
the basin condition used in the Maslov-four sphere exclusion. -/
theorem frameModels_commonMinimumBasins : CommonMinimumBasins (frameModels t h) := by
  intro a b
  refine mem_affineOpen_of_vanishingRows t h (minimumRows a) (b, 0) ?_
    (minimum_vanishingRows t h a)
  rintro ⟨j, he⟩
  exact j.succ_ne_zero (congrArg Prod.snd he)

/-- The physical critical minima of these actual models are pairwise distinct. -/
theorem frameModels_minima_injective : Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) := by
  intro a b he
  by_contra hab
  have hm := mem_affineOpen_of_vanishingRows t h (minimumRows a) (b, 1) (by
    rintro ⟨j, hj⟩
    exact hab (congrArg Prod.fst hj)) (minimum_vanishingRows t h a)
  have he' := congrArg trineShearCoordinates he
  simp only [cupInputPoint, trineShearCoordinates.apply_symm_apply] at he'
  change frameModels t h b ((frameModels t h a).symm (coordinateLine 0)) ∈ affineOpen (1 : Fin 4) at hm
  rw [he', Diffeomorph.apply_symm_apply] at hm
  simp [coordinateLine] at hm

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
