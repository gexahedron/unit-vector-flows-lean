module

public import JainFirst.Pairwise.HamiltonianImageContinuationTrineNativeSection
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedParameter
import all JainFirst.Pairwise.HamiltonianImageContinuationTrineIdentification
import all JainFirst.Pairwise.HamiltonianImageContinuationTrineCoefficients

/-!
# Literal supported Hamiltonian directions in the fixed-pair continuation tube

A supported direction is unchanged under the bounded source readout.
Its actual ambient field and native frame give the genuine zeroth-order
parameter column on every displaced point of the weighted tube.
-/

@[expose] public noncomputable section

open Complex Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Set ℂ}

/-- The actual target slice vanishes everywhere when its source point is
outside the support window. -/
theorem continuationHamiltonianOver_zero_off_window
    (K : ContinuationHamiltonianOver I M W) {w : Point} (hw : w ∉ ρ '' W) (x : M) :
    K.val (w,x) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := K.val) (fun h ↦ hw (K.property.2 h).1)

/-- The bounded source feature leaves the genuine supported direction
unchanged at every target point, on and off the compact core. -/
theorem continuationHamiltonianOver_at_boundedLength
    (K : ContinuationHamiltonianOver I M W) {R : ℝ} (hR : 0 ≤ R)
    (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) (w : Point) (x : M) :
    K.val ((continuationBoundedLength R w.1,w.2),x) = K.val (w,x) := by
  let w' : Point := (continuationBoundedLength R w.1,w.2)
  have ho (z : Point) (hz : z.1 ∉ Icc (-R) R) : z ∉ ρ '' W := by
    rintro ⟨p,hp,rfl⟩
    exact hz (hW p hp)
  by_cases hw : w.1 ∈ Icc (-R) R
  · rw [continuationBoundedLength_eq_of_mem hw, Prod.eta]
  have hw' : w'.1 ∉ Icc (-R) R := by
    intro hz
    by_cases hL : w.1 < -R
    · exact (not_le_of_gt (continuationBoundedLength_lt_left hR hL)) hz.1
    have hR' : R < w.1 := lt_of_not_ge fun h ↦ hw ⟨le_of_not_gt hL,h⟩
    exact (not_le_of_gt (lt_continuationBoundedLength_right hR hR')) hz.2
  exact (continuationHamiltonianOver_zero_off_window K (ho w' hw') x).trans
    (continuationHamiltonianOver_zero_off_window K (ho w hw) x).symm

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- The true residual direction vanishes off the source window on every
native map, not just on the chosen continuation solution. -/
theorem continuationHamiltonianDirection_zero_off_window
    (D : ContinuationData form) (f : C(ChordInterval × ChordInterval,M))
    (K : ContinuationHamiltonianOver I M W) {w : Point} (hw : w ∉ ρ '' W) :
    continuationHamiltonianDirection D f K.val w = 0 := by
  have he : (fun x : M ↦ K.val (w,x)) = fun _ ↦ 0 :=
    funext (continuationHamiltonianOver_zero_off_window K hw)
  unfold continuationHamiltonianDirection
  rw [he, SmoothTwoForm.hamiltonianVectorField_const]
  exact (D.complexStructure.tangentEndomorphism (w, stripMap f w)).map_zero

end JainFirst.Floer

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Z" => TrineContinuationSpatialJets
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)
local notation "Uₐ" => (sphereProductAmbientOpen (Fin 3) : Set Ambient)
local notation "ρ" => Complex.equivRealProdCLM

variable (f : C(Square, TrineProduct)) (D : ContinuationData trineProductForm)

/-- Actual Hamiltonian variation coefficient at a displaced finite feature
position. It keeps both source coordinates, not only transverse time. -/
def trineContinuationSpatialColumnFeature
    (K : ContinuationHamiltonian I₃ TrineProduct) (q : Z × Fibre) : Fibre :=
  let p := trineContinuationSpatialPrimary q
  let w := trineContinuationSpatialSourceAmbient f q
  trineSpatialResidualRead f p
    (trineContinuationSpatialAmbientComplex D w (trineContinuationSpatialAmbientHamiltonian K w))

theorem contDiffOn_trineContinuationSpatialColumnFeature
    (K : ContinuationHamiltonian I₃ TrineProduct) :
    ContDiffOn ℝ ∞ (trineContinuationSpatialColumnFeature f D K)
      (trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain f) := by
  let U := trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain f
  have hp : ContDiffOn ℝ ∞ trineContinuationSpatialPrimary U := contDiff_trineContinuationSpatialPrimary.contDiffOn
  have hm : MapsTo trineContinuationSpatialPrimary U (trineSpatialResidualDomain f) := fun _ h ↦ h
  have hR := (contDiffOn_trineSpatialResidualRead f).comp hp hm
  have ha : ContDiffOn ℝ ∞ (trineContinuationSpatialSourceAmbient f) U :=
    (contDiff_trineContinuationSpatialSourceAmbient f).contDiffOn
  have hA : MapsTo (trineContinuationSpatialSourceAmbient f) U (univ ×ˢ Uₐ) := fun _ h ↦ ⟨mem_univ _,h.2⟩
  have hJ := (contDiffOn_trineContinuationSpatialAmbientComplex D).comp ha hA
  have hX := (contDiffOn_trineContinuationSpatialAmbientHamiltonian K).comp ha hA
  exact hR.clm_apply (hJ.clm_apply hX)

variable {D} {input output : C(ChordInterval, TrineProduct)}
  (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

include hTube in
/-- On the full displaced ball, the finite variation is the exact native
Hamiltonian direction in the actual chart frame. -/
theorem trineContinuationSpatialColumnFeature_eq_native
    {P Q : StripData trineProductForm} {R : ℝ} (hR : 0 ≤ R)
    (hP : D.ExactOnStripData P (Iic (-R))) (hQ : D.ExactOnStripData Q (Ici R))
    {W : Set ℂ} (K : ContinuationHamiltonianOver I₃ TrineProduct W)
    (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R)
    (w : Point) (hw : w ∈ closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hq : (trineSpatialResidualFeatureMap u.map T w,x) ∈ trineSpatialResidualDomain u.map) :
    trineContinuationSpatialColumnFeature u.map D K.val (trineContinuationSpatialJetAt u T R w,x) =
      S.tube_frame w x hx (D.complexStructure.tangentEndomorphism (w,S.tube (w,x))
        (trineProductForm.hamiltonianVectorField (fun p ↦ K.val (w,p)) (S.tube (w,x)))) := by
  let q := (trineContinuationSpatialJetAt u T R w,x)
  let a := S.tube (w,x)
  let v : TangentSpace I₃ a := trineProductForm.hamiltonianVectorField (fun p ↦ K.val (w,p)) a
  let z := trineContinuationSpatialSourceAmbient u.map q
  have he : (fun p ↦ K.val ((continuationBoundedLength R w.1,w.2),p)) =
      (fun p ↦ K.val (w,p)) :=
    funext (continuationHamiltonianOver_at_boundedLength K hR hW w)
  have hX : trineContinuationSpatialAmbientHamiltonian K.val z = dι a v := by
    change trineContinuationSpatialAmbientHamiltonian K.val
      (trineContinuationSpatialSourceAmbient u.map (trineContinuationSpatialJetAt u T R w,x)) = _
    rw [trineContinuationSpatialSourceAmbient_eq_tube u T S hTube w hw x,
      trineContinuationSpatialAmbientHamiltonian_inclusion, he]
  change trineSpatialResidualRead u.map (trineSpatialResidualFeatureMap u.map T w,x)
      (trineContinuationSpatialAmbientComplex D z (trineContinuationSpatialAmbientHamiltonian K.val z)) = _
  rw [hX]
  have hJ : trineContinuationSpatialAmbientComplex D z (dι a v) =
      dι a (D.complexStructure.tangentEndomorphism (w,a) v) :=
    trineContinuationSpatialComplex_eq_tube u T S hTube hR hP hQ w hw x v
  rw [hJ]
  exact trineContinuationSpatialRead_eq_tube u T S hTube w x hx hq _

end JainFirst.Pairwise.TrineAmbient
