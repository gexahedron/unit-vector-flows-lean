module

public import JainFirst.TrineLagrangian
public import JainFirst.Floer.Triangle
import all JainFirst.TrineLagrangian
import all TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level

/-!
# The infinitesimal spanning hypothesis for the homogeneous trine

Evans--Lekili, arXiv:1401.4073v3, Lemma 3.3.1 (PDF pages 7--8), applies
to one homogeneous totally real boundary label. Here the actual diagonal
rotation fields span the actual tangent kernel of the trine moment map.

This is the geometric spanning hypothesis in their argument. It is not an
assertion that the mixed-label chord problem is regular. Identification of the
holomorphic action sections, pullback-bundle charts and native derivatives is
separate. The existing split/frame theorem retains its displayed
holomorphic-frame and generating-section hypotheses.
-/

public noncomputable section

open Matrix Module TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- CE03/AD03, adaptation. The actual tangent kernel of the trine moment level equals
the diagonal rotation orbit tangent space at every point of the boundary label. -/
theorem trineTangentKernel_eq_rotationOrbit (p : TrineProduct)
    (hp : trineMoment p = 0) :
    LinearMap.ker (isMomentMap_trineMoment.differential p) =
      trineRotationAction.orbitTangent p := by
  apply isMomentMap_trineMoment.ker_differential_eq_orbitTangent
    (isSymplectic_trineProductForm.isNondegenerate.nondegenerate_bilinFormAt p)
    (momentCocycle_trineMoment p)
  · rw [hp]
    exact (lieAnnihilator_eq_top_iff ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ)).2 (by simp)
  · rw [trineRotationAction.finrank_orbitTangent_of_isotropy_eq_bot p
      (trineRotation_isotropy_eq_bot p hp)]
    simp [finrank_so_three, Module.finrank_prod]

/-- CE03/AD03, adaptation. Every vector in the actual trine tangent kernel is the
evaluation of an actual diagonal rotation field. This verifies the infinitesimal
surjectivity hypothesis in the homogeneous-label regularity argument. -/
theorem trineTangentKernel_spanned_by_rotations (p : TrineProduct)
    (hp : trineMoment p = 0) (v : TangentSpace triangleModel p)
    (hv : v ∈ LinearMap.ker (isMomentMap_trineMoment.differential p)) :
    ∃ A : LieAlgebra.Orthogonal.so (Fin 3) ℝ, trineRotationAction A p = v := by
  rw [trineTangentKernel_eq_rotationOrbit p hp] at hv
  exact (trineRotationAction.mem_orbitTangent_iff p).1 hv

end JainFirst.PaperFaithful.Pearl2
