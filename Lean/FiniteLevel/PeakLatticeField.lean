import PeakLatticeTurn
/-!
# Unitary covariant shifts on the actual torus of color triples
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
abbrev Sections (M : Shape) := PiLp 2 (fun _ : Site M => Colour.Triple)
def transport (U : Field M) (i : Axis) : Sections M ≃ₗᵢ[ℝ] Sections M :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ Colour.Triple
    (Equiv.addRight (Prediction.d M i)).symm).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun x => Colour.adjoint (U (x,i))))

lemma transport_at (U : Field M) (i : Axis) (v : Sections M) (x : Site M) :
    transport U i v x = Colour.adjoint (U (x,i)) (v (Torus.step x i)) := rfl

lemma sections_le {v w : Sections M} (hc : 0 ≤ c)
    (e : ∀ x, ‖w x‖ ≤ c*‖v x‖) :
    ‖w‖ ≤ c*‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (e x) _

theorem square (U : Field M) (i j : Axis) (v : Sections M) (x : Site M) :
    transport U i (transport U j v) x =
      Colour.adjoint (Torus.face U x i j) (transport U j (transport U i v) x) := by
  rw [transport_at,transport_at,transport_at,transport_at,← adj_mul,← adj_mul,← adj_mul,
    Torus.steps x j i,Torus.face]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

#print axioms transport_at
#print axioms sections_le
#print axioms square

end YMCS.Peak.Lattice
