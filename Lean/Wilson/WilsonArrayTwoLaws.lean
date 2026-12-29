import WilsonArrayBeads
/-!
# Exact directed quadrature before thermal scaling
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}


namespace Atoms
variable (A : Atoms n)

theorem forward (s : ℝ) (u : m < n) :
    heat (A.left.law s) (s+delta n m) + heat (A.right.law s) (s+ -delta n m) =
      A.value (n+m) := by
  rw [read_law,read_law,value,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : A.base i ≤ 1
  · simp only [left,right,if_pos h,zero_mul,add_zero,mul_assoc,(bead_left (A.live i) u h).1]
  simp only [left,right,if_neg h,zero_mul,zero_add,mul_assoc,(bead_right (A.live i) u (lt_of_not_ge h)).1]

theorem backward (s : ℝ) (u : m < n) :
    heat (A.right.law s) (s+delta n m) + heat (A.left.law s) (s+ -delta n m) =
      A.value (n-m) := by
  rw [read_law,read_law,value,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : A.base i ≤ 1
  · simp only [left,right,if_pos h,zero_mul,zero_add,mul_assoc,(bead_left (A.live i) u h).2]
  simp only [left,right,if_neg h,zero_mul,add_zero,mul_assoc,(bead_right (A.live i) u (lt_of_not_ge h)).2]

end Atoms

def Side (D E : ∀ n, Atoms n) (G : ℝ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t < 1/2 → ∀ s : ℕ → ℝ, Tendsto
    (fun n => heat ((D n).law (s n)) (s n+point t n) +
      heat ((E n).law (s n)) (s n+ -point t n)) atTop (𝓝 (G t))

#print axioms Atoms.forward
#print axioms Atoms.backward
#print axioms Side
end YMCS.Torus.WilsonLoop.Profile.Quadrature
