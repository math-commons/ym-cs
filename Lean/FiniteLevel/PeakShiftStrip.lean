import PeakShiftMove
/-!
# A path of n shifts costs at most n elementary curvature commutations
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
def forward (S : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E := S.toLinearEquiv.toLinearMap

def iterate (S : E ≃ₗᵢ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | n+1 => (forward S).comp (iterate S n)

lemma forward_short (S : E ≃ₗᵢ[ℝ] E) : Short (forward S) := fun x => (S.norm_map x).le

lemma iterate_short (S : E ≃ₗᵢ[ℝ] E) (n : ℕ) : Short (iterate S n) := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih => exact (forward_short S).comp ih

def Curved (h : ℝ) (S T : E ≃ₗᵢ[ℝ] E) (c : ℝ) :=
  ∀ x, ‖comm h S T x‖ ≤ c*‖x‖

theorem Curved.forward (p : Curved h S T c) (hh : 0 < h) :
    Slides h S (Shift.forward T) (h*c) := by
  intro x
  have eq : diff h S (T x) - T (diff h S x) = h • comm h S T x := by
    simp only [diff_eq,D,comm,map_smul,map_sub,smul_smul]
    rw [show h*h⁻¹^2 = h⁻¹ by field_simp]
    module
  change ‖diff h S (T x) - T (diff h S x)‖ ≤ _
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p x) hh.le

theorem Curved.iterated (p : Curved h S T c) (hh : 0 < h) (hc : 0 ≤ c) (n : ℕ) :
    Slides h S (iterate T n) (n*(h*c)) := by
  induction n with
  | zero => intro x; simp [iterate]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (h*c)]
    exact (p.forward hh).comp ih (forward_short _) (iterate_short _ _) (by positivity)

#print axioms iterate_short
#print axioms Curved.forward
#print axioms Curved.iterated

end YMCS.Peak.Shift
