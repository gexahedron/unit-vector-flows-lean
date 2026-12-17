module

public import JainFirst.Native.BlockG2Translation
public import JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.StripRelativeClassSquare
import all JainFirst.StripCapsHomotopy
import all JainFirst.Floer.StripClass
import all JainFirst.Native.GluingConstantStrip
import all JainFirst.Native.BlockGPointwise

/-!
# The integral class on the native block translation quotient

Translation is homotopic to the identity through endpoint-preserving source
maps. The existing labelled-square homotopy theorem therefore descends the
actual integral mapping-cone class to every native strip orbit. This discharges
the class-map realization premise of both SLG pointwise gluing adapters.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Slice.Block

variable {t : ℝ} {input output : Chord t}

private abbrev labels (t : ℝ) :=
  stripLabels (TiltedTorus.vertexTorus t) trine ∘ finTwoEquiv

private def nativeSquare (u : NativeInterface.Strip input output) :
    LabelledSquare (labels t) (output.val chordStart) (input.val chordStart) where
  toContinuousMap := u.map
  mem_bottom := u.atLower
  mem_top := u.atUpper
  apply_left r := (u.atOutput r).trans
    (Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian output r)
  apply_right r := (u.atInput r).trans
    (Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian input r)

private def classRelabel (t : ℝ) :
    PolygonClass (TopCat.of (Fin 3 → UnitSphere)) (labels t) ⟶
      PolygonClass (TopCat.of (Fin 3 → UnitSphere))
        (stripLabels (TiltedTorus.vertexTorus t) trine) :=
  PolygonClass.map (labels t) (stripLabels (TiltedTorus.vertexTorus t) trine)
    (X := TopCat.of (Fin 3 → UnitSphere)) (Y := TopCat.of (Fin 3 → UnitSphere))
    (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv (fun _ _ h ↦ h)

private theorem classRelabel_nativeSquare (u : NativeInterface.Strip input output) :
    classRelabel t (nativeSquare u).polygonClass = u.polygonClass := by
  unfold classRelabel LabelledSquare.polygonClass
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side (X := TopCat.of (Fin 3 → UnitSphere))
    (Y := TopCat.of (Fin 3 → UnitSphere)),
    PolygonClass.labelledMap_side (X := TopCat.of (Fin 3 → UnitSphere))
      (Y := TopCat.of (Fin 3 → UnitSphere))]
  have hid (j : Fin 2) : PolygonClass.labelRestriction (labels t)
      (stripLabels (TiltedTorus.vertexTorus t) trine)
      (X := TopCat.of (Fin 3 → UnitSphere)) (Y := TopCat.of (Fin 3 → UnitSphere))
      (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv
        (fun _ _ h ↦ h) j = 𝟙 (TopCat.of (labels t j)) := by
    ext
    rfl
  simp only [hid, chainComplexMap_squareSimplexChain]
  rfl

private def shiftedInterval (a : ℝ) : C(unitInterval, unitInterval) :=
  ⟨lengthShift a, continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩

private theorem related_square (u v : NativeInterface.Strip input output) (a : ℝ)
    (ha : ∀ s r, u.map (stripParameter s, r) = v.map (stripParameter (s + a), r)) :
    (nativeSquare u).toContinuousMap =
      ((nativeSquare v).reparam (shiftedInterval a) (ContinuousMap.id _)
        (lengthShift_start a) (lengthShift_finish a) rfl rfl).toContinuousMap := by
  have hc := Gluing.denseRange_stripParameter.equalizer
    (nativeSquare u).toContinuousMap.curry.continuous
    ((nativeSquare v).reparam (shiftedInterval a) (ContinuousMap.id _)
      (lengthShift_start a) (lengthShift_finish a) rfl rfl).toContinuousMap.curry.continuous
      (by
        funext s
        apply ContinuousMap.ext
        intro r
        change u.map (stripParameter s, r) = v.map (lengthShift a (stripParameter s), r)
        rw [lengthShift_stripParameter]
        exact ha s r)
  apply ContinuousMap.ext
  intro p
  exact congrArg (fun f : ChordInterval → C(ChordInterval, Fin 3 → UnitSphere) ↦
    f p.1 p.2) hc

private theorem square_ext {L : Fin 2 → Set (Fin 3 → UnitSphere)} {xm xp}
    {w v : LabelledSquare L xm xp} (h : w.toContinuousMap = v.toContinuousMap) : w = v := by
  cases w
  cases v
  cases h
  rfl

/-- The native integral class is invariant under the actual strip translation relation. -/
theorem polygonClass_eq_of_translation
    (u v : {u : NativeInterface.Strip input output // u.Nonstationary})
    (h : (stripTranslation input output).r u v) : u.val.polygonClass = v.val.polygonClass := by
  obtain ⟨a, ha⟩ := h
  have hsq := related_square u.val v.val a ha
  have hclass : (nativeSquare u.val).polygonClass = (nativeSquare v.val).polygonClass := by
    have heq : nativeSquare u.val =
        (nativeSquare v.val).reparam (shiftedInterval a) (ContinuousMap.id _)
          (lengthShift_start a) (lengthShift_finish a) rfl rfl := by
      exact square_ext hsq
    rw [heq]
    exact ((nativeSquare v.val).labelledHomotopic_reparam (shiftedInterval a)
      (ContinuousMap.id _) (lengthShift_start a) (lengthShift_finish a)
        rfl rfl).polygonClass_eq.symm
  rw [← classRelabel_nativeSquare u.val, ← classRelabel_nativeSquare v.val]
  exact congrArg (classRelabel t) hclass

/-- The canonical integral labelled class of an actual native block strip orbit. -/
def stripClass (q : NativeInterface.StripModuli input output) : BlockG.StripRelativeClass t :=
  Quotient.lift (fun u ↦ u.val.polygonClass) polygonClass_eq_of_translation q

/-- The quotient class is the literal native polygon class of every representative. -/
@[simp] theorem stripClass_mk
    (u : {u : NativeInterface.Strip input output // u.Nonstationary}) :
    stripClass (BlockG.stripModuliPoint u) = u.val.polygonClass := by
  rfl

/-- A continuous family of actual block strips with fixed chords preserves its integral
class. The homotopy is evaluation of the actual compactified maps at every parameter. -/
theorem polygonClass_eq_of_continuous_family
    (u : unitInterval → NativeInterface.Strip input output)
    (hcont : Continuous (fun a ↦ (u a).map)) :
    (u 0).polygonClass = (u 1).polygonClass := by
  let H : (nativeSquare (u 0)).toContinuousMap.Homotopy
      (nativeSquare (u 1)).toContinuousMap :=
    { toFun p := (u p.1).map p.2
      continuous_toFun := continuous_eval.comp
        ((hcont.comp continuous_fst).prodMk continuous_snd)
      map_zero_left _ := rfl
      map_one_left _ := rfl }
  have hsq : (nativeSquare (u 0)).polygonClass = (nativeSquare (u 1)).polygonClass := by
    apply LabelledSquare.polygonClass_eq_of_homotopy _ _ H
    · exact fun a s ↦ (u a).atLower s
    · exact fun a s ↦ (u a).atUpper s
    · exact fun a r ↦ ((u a).atOutput r).trans
        (Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian output r)
    · exact fun a r ↦ ((u a).atInput r).trans
        (Gluing.chord_constant_of_zeroHamiltonian stripData stripData_hamiltonian input r)
  rw [← classRelabel_nativeSquare (u 0), ← classRelabel_nativeSquare (u 1)]
  exact congrArg (classRelabel t) hsq

/-- The fixed two-level convergence relation already forces eventual equality in the
canonical integral quotient class. No auxiliary class map needs to be assumed. -/
theorem twoLevelConvergence_eventually_class
    (u : ℕ → NativeInterface.StripModuli input output) (b : BrokenStrip input output)
    (h : BlockG.TwoLevelConvergence u b) :
    ∀ᶠ k in Filter.atTop, stripClass (u k) = b.polygonClass := by
  obtain ⟨v, hv, _, _, _, _, hc⟩ := h
  filter_upwards [hc] with k hk
  rw [← hv k, stripClass_mk]
  exact hk

end JainFirst.Native.BlockG2
