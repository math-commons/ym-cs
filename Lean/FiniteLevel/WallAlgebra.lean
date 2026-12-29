import WallPair
/-!
# Real Hilbert-Schmidt pairings and a dimension-free product inequality
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

def dot (A B : Mat J) := (trace (Aᴴ * B)).re

lemma dot_symm (A B : Mat J) : dot A B = dot B A := by
  have t := congrArg Complex.re (trace_conjTranspose (Aᴴ * B))
  simpa only [dot,conjTranspose_mul,conjTranspose_conjTranspose,Complex.star_def,
    Complex.conj_re] using t.symm

lemma dot_add (A B C : Mat J) : dot (A+B) C = dot A C + dot B C := by
  simp [dot,Matrix.add_mul]

lemma dot_scale (A B : Mat J) (a : ℝ) :
    dot ((a:ℂ) • A) B = a * dot A B := by
  simp [dot]

lemma size_form (A B : Mat J) (t : ℝ) :
    size ((t:ℂ) • A + B) = t*t*size A + 2*t*dot A B + size B := by
  change dot _ _ = _
  rw [dot_add,dot_scale,dot_symm A,dot_add,dot_scale,dot_symm B A,
    dot_symm B (_ + _),dot_add,dot_scale]
  change t * (t * size A + dot A B) + (t * dot A B + size B) = _
  ring

lemma size_adj (A : Mat J) : size Aᴴ = size A := by
  rw [size,conjTranspose_conjTranspose,trace_mul_comm]
  rfl

open scoped Matrix.Norms.Frobenius

lemma size_norm (A : Mat J) : size A = ‖A‖ ^ 2 := by
  rw [size_eq,Finset.sum_comm,frobenius_norm_def]
  simp_rw [Real.rpow_two,← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem size_mul (A B : Mat J) : size (A*B) ≤ size A * size B := by
  simp only [size_norm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul _ _) _

theorem quadratic {a b c : ℝ} (p : ∀ t : ℝ, 0 ≤ t*t*a + 2*t*b + c) :
    b^2 ≤ a*c := by
  have x : discrim a (2*b) c ≤ 0 :=
    discrim_le_zero (fun t => by linarith only [p t])
  unfold discrim at x
  linarith only [x]

#print axioms dot_symm
#print axioms dot_add
#print axioms dot_scale
#print axioms size_form
#print axioms size_adj
#print axioms size_norm
#print axioms size_mul
#print axioms quadratic

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
