import WardRow
import WardKernel
/-!
# Reduction of a square covariance to the four pairs of boundary currents
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {A : Type*} [AddCommGroup A] (u : Fin 3 → A)
variable (f g : A → ℂ) (F : Fin 3 → A → ℂ)
variable (s : ℕ)

def primitive (v : A) (f : A → ℂ) := diff (-v) (diff v f)

lemma plane_kernel : kernel u 2 f 2 = primitive (u 0) f + primitive (u 1) f := by
  simp only [kernel,Pi.sub_apply,source,if_true,lap,divg,back,primitive]
  rw [diff_comm (-u 0), diff_comm (-u 1), diff_comm (-u 2)]
  abel

def edges (v w : A) (s : ℕ) (f : A → ℂ) :=
  2 * row v s f 0 - row v s f (s • w) - row v s f (-(s • w))

lemma row_primitive (v w : A) :
    row v s (row w s (primitive w f)) 0 = edges v w s f := by
  unfold primitive
  rw [row]
  simp only [row_diff]
  simp only [edges, row, zero_add, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show i • v - j • v + s • w = s • w + i • v - j • v by abel,
    show i • v - j • v - s • w = -(s • w) + i • v - j • v by abel]

theorem surface_boundary :
    row (u 0) s (row (u 1) s (kernel u 2 f 2)) 0 =
      edges (u 0) (u 1) s f + edges (u 1) (u 0) s f := by
  rw [plane_kernel]
  have e (v : A) (a b : A → ℂ) :
      row v s (a+b) = row v s a + row v s b := by
    funext x
    exact row_add _ _ _ _ _
  rw [e, e, Pi.add_apply, row_primitive, row_cross, row_primitive, add_comm]

#print axioms plane_kernel
#print axioms row_primitive
#print axioms surface_boundary

end YMCS.Curvature
