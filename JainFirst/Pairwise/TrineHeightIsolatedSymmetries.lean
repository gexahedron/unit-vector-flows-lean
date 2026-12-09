module

public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Native.StripReversalClass
import all JainFirst.Pairwise.TrineAmbientOtherCircle

/-!
# Both height symmetries on the full native strip carrier

For every prescribed height datum with the two geometric symmetries, the
antipodal reversal acts on all isolated native orbits. The ordinary factor swap
is obtained by composing the reversals for the antipode and its composition with
the factor swap. The two source reflections cancel literally.

The statements concern the already fixed compact-open quotient topology and do
not use an assigned Fredholm index, regularity, or a finite-strip hypothesis.
Class naturality and the coefficient gauges are separate assertions.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem swapLast_globalTrine : MapsTo swapLast globalTrine globalTrine := by
  intro p hp
  change trineMomentCoordinates (swapLast p) = 0
  rw [trineMomentCoordinates_eq_zero_iff, swapLast_trineMoment]
  exact (trineMomentCoordinates_eq_zero_iff p).mp hp

private theorem swapLast_globalEquators : MapsTo swapLast globalEquators globalEquators := by
  rintro p ⟨h₁, h₂, h₃⟩
  exact ⟨h₁, h₃, h₂⟩

private theorem swapAntipode_involutive : Involutive (swapLast ∘ ambientAntipode) := by
  intro p
  change swapLast (ambientAntipode (swapLast (ambientAntipode p))) = p
  have hcomm (q : TrineProduct) :
      swapLast (ambientAntipode q) = ambientAntipode (swapLast q) := rfl
  rw [hcomm, swapLast_twice, ambientAntipode_twice]

/-- The literal factor permutation on integral classes with the original two labels. -/
def heightSwapLabelledClassMap :
    PolygonClass (TopCat.of TrineProduct) (stripLabels globalTrine globalEquators) ⟶
      PolygonClass (TopCat.of TrineProduct) (stripLabels globalTrine globalEquators) :=
  PolygonClass.map (X := TopCat.of TrineProduct) (Y := TopCat.of TrineProduct)
    (stripLabels globalTrine globalEquators)
    (stripLabels globalTrine globalEquators)
    (TopCat.ofHom (⟨swapLast, swapLast.continuous⟩ : C(TrineProduct, TrineProduct)))
    (id : Bool → Bool) (by
      intro b
      cases b
      · exact swapLast_globalTrine
      · exact swapLast_globalEquators)

private theorem swapAntipode_mfderiv (p : TrineProduct) (v : TangentSpace I₃ p) :
    mfderiv I₃ I₃ (swapLast ∘ ambientAntipode) p v =
      mfderiv I₃ I₃ swapLast (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v) :=
  mfderiv_comp_apply p (swapLast.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_ambientAntipode.mdifferentiableAt (by simp)) v

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

/-- The third nonidentity involution gives an actual native reversal for every
prescribed height datum with both symmetries. -/
def prescribedHeightSwapReversal : StripAntiSymmetry D globalTrine globalEquators :=
  StripAntiSymmetry.ofOddHamiltonian D globalTrine globalEquators
    ⟨swapLast ∘ ambientAntipode, swapLast.contMDiff.comp contMDiff_ambientAntipode⟩
    (by exact swapAntipode_involutive)
    (by exact swapLast_globalTrine.comp ambientAntipode_globalTrine)
    (by exact swapLast_globalEquators.comp ambientAntipode_globalEquators)
    (by
      intro p v w
      change trineProductForm.eval₂ (swapLast (ambientAntipode p))
        (mfderiv I₃ I₃ (swapLast ∘ ambientAntipode) p v)
        (mfderiv I₃ I₃ (swapLast ∘ ambientAntipode) p w) = _
      rw [swapAntipode_mfderiv, swapAntipode_mfderiv]
      exact (swapLast_area (ambientAntipode p) _ _).trans (ambientAntipode_antiForm p v w))
    (by
      intro t p v
      change D.complexStructure.tangentEndomorphism (t, swapLast (ambientAntipode p))
        (mfderiv I₃ I₃ (swapLast ∘ ambientAntipode) p v) =
          -mfderiv I₃ I₃ (swapLast ∘ ambientAntipode) p
            (D.complexStructure.tangentEndomorphism (t, p) v)
      rw [swapAntipode_mfderiv, swapAntipode_mfderiv, hP, hρ, map_neg])
    (by
      intro t p
      change D.hamiltonian (t, swapLast (ambientAntipode p)) = -D.hamiltonian (t, p)
      rw [hH, hH, firstSphereHeightHamiltonian_swapLast,
        firstSphereHeightHamiltonian_antipode])

/-- The actual antipodal reversal on the full all-isolated carrier. -/
def prescribedHeightReversalIsolated
    {input output : HamiltonianChord D globalTrine globalEquators} :
    SplitProduct.IsolatedStrip input output ≃ₜ
      SplitProduct.IsolatedStrip
        ((prescribedHeightReversal ε D hH hρ).chord output)
        ((prescribedHeightReversal ε D hH hρ).chord input) :=
  (prescribedHeightReversal ε D hH hρ).isolatedStripHomeomorph

/-- Two antipodal reversals give the ordinary factor swap on actual strips. -/
def prescribedHeightSwapStripHomeomorph
    {input output : HamiltonianChord D globalTrine globalEquators} :=
  (prescribedHeightReversal ε D hH hρ).doubleReversalStripHomeomorph
    (input := input) (output := output) (prescribedHeightSwapReversal ε D hH hρ hP)

/-- The composed map is the literal ordinary factor permutation on every
point of the compactified strip, including its boundary and ends. -/
@[simp] theorem prescribedHeightSwapStripHomeomorph_map
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (z : ChordInterval × ChordInterval) :
    (prescribedHeightSwapStripHomeomorph ε D hH hρ hP u).map z = swapLast (u.map z) := by
  rw [prescribedHeightSwapStripHomeomorph,
    StripAntiSymmetry.doubleReversalStripHomeomorph_map]
  change swapLast (ambientAntipode (ambientAntipode (u.map z))) = _
  rw [ambientAntipode_twice]

/-- Both transformed chord maps are literally obtained by the same factor swap. -/
@[simp] theorem prescribedHeightSwap_chord_apply
    (x : HamiltonianChord D globalTrine globalEquators) (t : ChordInterval) :
    ((prescribedHeightSwapReversal ε D hH hρ hP).chord
      ((prescribedHeightReversal ε D hH hρ).chord x)).val t = swapLast (x.val t) := by
  change swapLast (ambientAntipode (ambientAntipode (x.val t))) = _
  rw [ambientAntipode_twice]

/-- The ordinary factor swap carries the exact signed native class to its
ordinary labelled pushforward, with no orientation sign. -/
theorem prescribedHeightSwapStripHomeomorph_polygonClass
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) :
    (prescribedHeightSwapStripHomeomorph ε D hH hρ hP u).polygonClass =
      heightSwapLabelledClassMap u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, u.polygonClass_eq_signedSquareClass]
  unfold heightSwapLabelledClassMap
  rw [signedSquareClass_map]
  have he : (prescribedHeightSwapStripHomeomorph ε D hH hρ hP u).map =
      (⟨swapLast, swapLast.continuous⟩ : C(TrineProduct, TrineProduct)).comp u.map :=
    ContinuousMap.ext (prescribedHeightSwapStripHomeomorph_map ε D hH hρ hP u)
  simp only [he]
  rfl

/-- The literal ordinary factor swap descends to the native translation quotient. -/
def prescribedHeightSwapModuliHomeomorph
    {input output : HamiltonianChord D globalTrine globalEquators} :=
  (prescribedHeightReversal ε D hH hρ).doubleReversalModuliHomeomorph
    (input := input) (output := output) (prescribedHeightSwapReversal ε D hH hρ hP)

/-- Its restriction counts exactly the original all-isolated carrier. -/
def prescribedHeightSwapIsolated
    {input output : HamiltonianChord D globalTrine globalEquators} :=
  (prescribedHeightReversal ε D hH hρ).doubleReversalIsolatedHomeomorph
    (input := input) (output := output) (prescribedHeightSwapReversal ε D hH hρ hP)

/-- Ordinary factor-swap naturality on the full native translation quotient. -/
theorem prescribedHeightSwapModuliHomeomorph_polygonClass
    {input output : HamiltonianChord D globalTrine globalEquators}
    (q : StripModuli input output) :
    (prescribedHeightSwapModuliHomeomorph ε D hH hρ hP q).polygonClass =
      heightSwapLabelledClassMap q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    change ((prescribedHeightReversal ε D hH hρ).doubleReversalModuliHomeomorph
      (prescribedHeightSwapReversal ε D hH hρ hP)
      (Quotient.mk (stripTranslation input output) u)).polygonClass = _
    rw [StripAntiSymmetry.doubleReversalModuliHomeomorph_mk,
      StripModuli.polygonClass_mk, StripModuli.polygonClass_mk]
    exact prescribedHeightSwapStripHomeomorph_polygonClass ε D hH hρ hP u.val

/-- Every isolated orbit has the same literal factor-swap class action. -/
theorem prescribedHeightSwapIsolated_polygonClass
    {input output : HamiltonianChord D globalTrine globalEquators}
    (q : SplitProduct.IsolatedStrip input output) :
    (prescribedHeightSwapIsolated ε D hH hρ hP q).val.polygonClass =
      heightSwapLabelledClassMap q.val.polygonClass :=
  prescribedHeightSwapModuliHomeomorph_polygonClass ε D hH hρ hP q.val

/-- The ordinary factor-swap carrier is nonempty exactly when its original
full native carrier is nonempty. -/
theorem prescribedHeightSwap_nonempty_isolated_iff
    {input output : HamiltonianChord D globalTrine globalEquators} :
    Nonempty (SplitProduct.IsolatedStrip input output) ↔
      Nonempty (SplitProduct.IsolatedStrip
        ((prescribedHeightSwapReversal ε D hH hρ hP).chord
          ((prescribedHeightReversal ε D hH hρ).chord input))
        ((prescribedHeightSwapReversal ε D hH hρ hP).chord
          ((prescribedHeightReversal ε D hH hρ).chord output))) :=
  (prescribedHeightSwapIsolated ε D hH hρ hP).toEquiv.nonempty_congr

end JainFirst.Pairwise.TrineAmbient
