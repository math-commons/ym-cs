import FlowSampling
/-!
# Differentiating purity on the relative coupling window
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

def pureValue (k : ℤ) (n m j : ℕ) (x : ℝ) := exp (-logRatio k n m j x)

def speed (k : ℤ) (n m j : ℕ) (x : ℝ) := pureValue k n m j x * (-grad k n m j x)

lemma pure_pos (k : ℤ) (n m j : ℕ) (x : ℝ) : 0 < pureValue k n m j x := exp_pos _

lemma pure_deriv (k : ℤ) (n m j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    HasDerivAt (pureValue k n m j) (speed k n m j x) x :=
  (first k n m j h).neg.exp

def acceleration (k : ℤ) (n m j : ℕ) (x : ℝ) :=
  pureValue k n m j x * (grad k n m j x ^ 2 - curve k n m j x)

lemma speed_deriv (k : ℤ) (n m j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    HasDerivAt (speed k n m j) (acceleration k n m j x) x := by
  have w := (pure_deriv k n m j h).mul (curve_at k n m j h).neg
  rw [show acceleration k n m j x =
    speed k n m j x * (-grad k n m j x) + pureValue k n m j x * (-curve k n m j x) by
    unfold speed acceleration
    ring]
  exact w

theorem acceleration_bound (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2)
    (a : |localScale k n m j x| < 1) (b : pureValue k n m j x ≤ C) :
    |acceleration k n m j x| ≤ C * (4 + bound k D) * size n m j ^ 2 := by
  have f : |grad k n m j x| ≤ 2 * size n m j := by
    rw [grad_eq,abs_mul,abs_of_pos (mul_pos two_pos (size_pos _ _ _))]
    exact mul_le_of_le_one_right (mul_pos two_pos (size_pos _ _ _)).le a.le
  rw [acceleration,abs_mul,abs_of_pos (pure_pos _ _ _ _ _),mul_assoc C]
  refine mul_le_mul b ((abs_sub _ _).trans ?_) (abs_nonneg _) ((pure_pos _ _ _ _ _).le.trans b)
  rw [abs_of_nonneg (sq_nonneg _)]
  have y := pow_le_pow_left₀ (abs_nonneg _) f 2
  rw [sq_abs] at y
  linarith only [y,curve_bound u v p h k]

#print axioms pure_deriv
#print axioms speed_deriv
#print axioms acceleration_bound

end YMCS.Marked.FiniteLevel.Flow
