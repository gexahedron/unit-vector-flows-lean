module

public import JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-!
# The literal full-dart outgoing ambient homeomorphism

Lift the already selected two-sphere homeomorphism and its existing Hamiltonian
homotopy to the original dart product. The selected edge uses exactly
`nativeTraceSphereEndData`; every other dart is unchanged. No new sphere map,
ambient support identity or desired homotopy is an input.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Topology

namespace JainFirst.Pairwise

open GraphTrace

set_option autoImplicit false

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pair" => (UnitSphere × UnitSphere)

/-- The literal inverse acts by the inverse of the SAME selected sphere map
on the selected pair, and fixes all remaining original coordinates. -/
def nativeTraceEdgeEndHomeomorphInv {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (x : D → UnitSphere) (d : D) : UnitSphere :=
  if d.1 = e then
    if d.2 then
      ((nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
        (x (e, false), x (e, true))).2
    else
      ((nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
        (x (e, false), x (e, true))).1
  else x d

omit [Fintype E] in
@[simp] theorem nativeTraceEdgeEndHomeomorphInv_at_edge {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    (nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, false),
      nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, true)) =
      (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
        (x (e, false), x (e, true)) := by
  simp [nativeTraceEdgeEndHomeomorphInv]

omit [Fintype E] in
@[simp] theorem nativeTraceEdgeEndHomeomorphInv_away {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere)
    (d : D) (hd : d.1 ≠ e) :
    nativeTraceEdgeEndHomeomorphInv hR hsmall e x d = x d := by
  simp [nativeTraceEdgeEndHomeomorphInv, hd]

/-- The actual selected outgoing map, as a homeomorphism of the entire
original dart product, with the explicit inverse above. -/
def nativeTraceEdgeEndHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) : (D → UnitSphere) ≃ₜ (D → UnitSphere) where
  toFun := nativeTraceEdgeEndMap hR hsmall e
  invFun := nativeTraceEdgeEndHomeomorphInv hR hsmall e
  left_inv x := by
    funext d
    rcases d with ⟨f, b⟩
    by_cases hf : f = e
    · subst f
      have hp :
          (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
            (nativeTraceEdgeEndMap hR hsmall e x (e, false),
              nativeTraceEdgeEndMap hR hsmall e x (e, true)) =
            (x (e, false), x (e, true)) := by
        rw [nativeTraceEdgeEndMap_at_edge]
        exact (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm_apply_apply _
      cases b
      · simpa [nativeTraceEdgeEndHomeomorphInv] using congrArg Prod.fst hp
      · simpa [nativeTraceEdgeEndHomeomorphInv] using congrArg Prod.snd hp
    · rw [nativeTraceEdgeEndHomeomorphInv_away hR hsmall e _ (f, b) hf,
        nativeTraceEdgeEndMap_away hR hsmall e x (f, b) hf]
  right_inv x := by
    funext d
    rcases d with ⟨f, b⟩
    by_cases hf : f = e
    · subst f
      have hp :
          nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
            (nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, false),
              nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, true)) =
            (x (e, false), x (e, true)) := by
        rw [nativeTraceEdgeEndHomeomorphInv_at_edge]
        exact (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).apply_symm_apply _
      have hm := nativeTraceEdgeEndMap_at_edge hR hsmall e
        (nativeTraceEdgeEndHomeomorphInv hR hsmall e x)
      cases b
      · exact (congrArg Prod.fst hm).trans (congrArg Prod.fst hp)
      · exact (congrArg Prod.snd hm).trans (congrArg Prod.snd hp)
    · rw [nativeTraceEdgeEndMap_away hR hsmall e _ (f, b) hf,
        nativeTraceEdgeEndHomeomorphInv_away hR hsmall e x (f, b) hf]
  continuous_toFun := (contMDiff_nativeTraceEdgeEndMap hR hsmall e).continuous
  continuous_invFun := by
    apply continuous_pi
    intro d
    by_cases hd : d.1 = e
    · have hPair : Continuous (fun x : D → UnitSphere ↦ (x (e, false), x (e, true))) :=
        (continuous_apply (e, false)).prodMk (continuous_apply (e, true))
      have hEnd := (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm.continuous.comp hPair
      cases hb : d.2
      · simpa [nativeTraceEdgeEndHomeomorphInv, hd, hb] using hEnd.fst
      · simpa [nativeTraceEdgeEndHomeomorphInv, hd, hb] using hEnd.snd
    · simpa [nativeTraceEdgeEndHomeomorphInv, hd] using
        (continuous_apply d : Continuous (fun x : D → UnitSphere ↦ x d))

@[simp] theorem nativeTraceEdgeEndHomeomorph_apply {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    nativeTraceEdgeEndHomeomorph hR hsmall e x = nativeTraceEdgeEndMap hR hsmall e x := rfl

@[simp] theorem nativeTraceEdgeEndHomeomorph_symm_apply {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    (nativeTraceEdgeEndHomeomorph hR hsmall e).symm x =
      nativeTraceEdgeEndHomeomorphInv hR hsmall e x := rfl

/-- The full outgoing support identity is the already proved actual identity
for this literal map, now expressed through its homeomorphism package. -/
theorem nativeTraceEdgeEndHomeomorph_image_edgeStage_insert {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (stage : Finset E) :
    nativeTraceEdgeEndHomeomorph hR hsmall e '' edgeStage (insert e stage) =
      nativeTraceOutgoingStage R stage e :=
  nativeTraceEdgeEndMap_image_edgeStage_insert hR hsmall e stage

/-- Lift the existing selected two-sphere Hamiltonian homotopy to the complete
original dart product, fixing every dart away from the selected edge. -/
def nativeTraceEdgeEndHomotopy {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) : ContinuousMap.Homotopy (ContinuousMap.id (D → UnitSphere))
      (nativeTraceEdgeEndHomeomorph hR hsmall e : C(D → UnitSphere, D → UnitSphere)) := by
  let K := nativeSphereEndHomeomorphHomotopy (nativeTraceSphereEndData hR hsmall)
  refine
    { toFun := fun q d ↦ if d.1 = e then
        if d.2 then (K (q.1, (q.2 (e, false), q.2 (e, true)))).2
        else (K (q.1, (q.2 (e, false), q.2 (e, true)))).1
        else q.2 d
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · apply continuous_pi
    intro d
    by_cases hd : d.1 = e
    · have hPair : Continuous (fun q : unitInterval × (D → UnitSphere) ↦
          (q.2 (e, false), q.2 (e, true))) :=
        ((continuous_apply (e, false)).comp continuous_snd).prodMk
          ((continuous_apply (e, true)).comp continuous_snd)
      have hEnd := K.continuous.comp (continuous_fst.prodMk hPair)
      cases hb : d.2
      · simpa [hd, hb] using hEnd.fst
      · simpa [hd, hb] using hEnd.snd
    · simp only [ite_eq_right hd]
      change Continuous (fun q : unitInterval × (D → UnitSphere) ↦ q.2 d)
      exact (continuous_apply d).comp continuous_snd
  · intro x
    funext d
    rcases d with ⟨f, b⟩
    by_cases hf : f = e
    · subst f
      have h := K.apply_zero (x (e, false), x (e, true))
      cases b
      · simpa only [ite_true, Bool.false_eq_true, ite_false, ContinuousMap.id_apply] using
          congrArg Prod.fst h
      · simpa only [ite_true, ContinuousMap.id_apply] using congrArg Prod.snd h
    · simp [hf]
  · intro x
    change (fun d : D ↦ if d.1 = e then
        if d.2 then (K (1, (x (e, false), x (e, true)))).2
        else (K (1, (x (e, false), x (e, true)))).1
        else x d) = nativeTraceEdgeEndMap hR hsmall e x
    funext d
    rcases d with ⟨f, b⟩
    by_cases hf : f = e
    · subst f
      have h := K.apply_one (x (e, false), x (e, true))
      have hm := nativeTraceEdgeEndMap_at_edge hR hsmall e x
      cases b
      · simpa only [ite_true, Bool.false_eq_true, ite_false] using
          (congrArg Prod.fst h).trans (congrArg Prod.fst hm).symm
      · simpa only [ite_true] using
          (congrArg Prod.snd h).trans (congrArg Prod.snd hm).symm
    · simpa only [ite_eq_right hf] using
        (nativeTraceEdgeEndMap_away hR hsmall e x (f, b) hf).symm

@[simp] theorem nativeTraceEdgeEndHomotopy_zero {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    nativeTraceEdgeEndHomotopy hR hsmall e (0, x) = x :=
  (nativeTraceEdgeEndHomotopy hR hsmall e).map_zero_left x

@[simp] theorem nativeTraceEdgeEndHomotopy_one {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (x : D → UnitSphere) :
    nativeTraceEdgeEndHomotopy hR hsmall e (1, x) = nativeTraceEdgeEndMap hR hsmall e x :=
  (nativeTraceEdgeEndHomotopy hR hsmall e).map_one_left x

@[simp] theorem nativeTraceEdgeEndHomotopy_away {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (t : unitInterval)
    (x : D → UnitSphere) (d : D) (hd : d.1 ≠ e) :
    nativeTraceEdgeEndHomotopy hR hsmall e (t, x) d = x d := by
  change (if d.1 = e then
      if d.2 then
        (nativeSphereEndHomeomorphHomotopy (nativeTraceSphereEndData hR hsmall)
          (t, (x (e, false), x (e, true)))).2
      else
        (nativeSphereEndHomeomorphHomotopy (nativeTraceSphereEndData hR hsmall)
          (t, (x (e, false), x (e, true)))).1
      else x d) = x d
  exact ite_eq_right hd

/-- The homotopy uses the SAME pre-existing local homotopy at the selected
pair at every time, rather than only agreeing at its endpoints. -/
@[simp] theorem nativeTraceEdgeEndHomotopy_at_edge {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (t : unitInterval)
    (x : D → UnitSphere) :
    (nativeTraceEdgeEndHomotopy hR hsmall e (t, x) (e, false),
      nativeTraceEdgeEndHomotopy hR hsmall e (t, x) (e, true)) =
      nativeSphereEndHomeomorphHomotopy (nativeTraceSphereEndData hR hsmall)
        (t, (x (e, false), x (e, true))) := by
  let p := nativeSphereEndHomeomorphHomotopy (nativeTraceSphereEndData hR hsmall)
    (t, (x (e, false), x (e, true)))
  change ((if e = e then p.1 else x (e, false)),
    (if e = e then p.2 else x (e, true))) = p
  simp

end JainFirst.Pairwise
