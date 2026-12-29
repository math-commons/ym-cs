import FlowCurvature
/-!
# Log ratio and two derivatives in the relative coupling coordinate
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

def size (n m j : ℕ) := volume (regularGrid m) n (j+1)
def logRatio (k : ℤ) (n m j : ℕ) (x : ℝ) := board k n m j (base j * x)

def delta (k : ℤ) (n m j : ℕ) (β : ℝ) :=
  siteMean k (unitBox n m j 2) β - siteMean k (unitBox n m j 1) β

def grad (k : ℤ) (n m j : ℕ) (x : ℝ) :=
  (2 * Stencil.slope (unitBox n m j 1) k (base j * x) -
    Stencil.slope (unitBox n m j 2) k (base j * x)) * base j

def curve (k : ℤ) (n m j : ℕ) (x : ℝ) :=
  (2 * fluctuation (unitBox n m j 1) k (base j * x) -
    fluctuation (unitBox n m j 2) k (base j * x)) * base j ^ 2

lemma rel (j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) : PeriodBand j (base j*x) :=
  ⟨le_mul_of_one_le_right (base_pos j).le h.1,
    (mul_le_mul_of_nonneg_left h.2 (base_pos j).le).trans_eq (mul_comm _ _)⟩

lemma grad_eq (k : ℤ) (n m j : ℕ) (x : ℝ) :
    grad k n m j x = 2 * size n m j * (base j * delta k n m j (base j * x)) := by
  rw [grad,negative,negative,origin,origin,unitBox,unitBox,copies,size,delta,volume]
  unfold unitBox
  ring

theorem first (k : ℤ) (n m j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    HasDerivAt (logRatio k n m j) (grad k n m j x) x := by
  have q := (rel j h).pos
  have t := (((logarithmic (unitBox n m j 1) k q.le).const_mul 2).sub
    (logarithmic (unitBox n m j 2) k q.le)).comp x ((hasDerivAt_id' x).const_mul (base j))
  rw [mul_one] at t
  exact t

theorem curve_at (k : ℤ) (n m j : ℕ) (h : x ∈ Set.Icc (1:ℝ) 2) :
    HasDerivAt (grad k n m j) (curve k n m j x) x := by
  have q := (rel j h).pos
  have t := ((((slope_derivative (unitBox n m j 1) k q).const_mul 2).sub
    (slope_derivative (unitBox n m j 2) k q)).comp x
      ((hasDerivAt_id' x).const_mul (base j))).mul_const (base j)
  rw [mul_one,mul_assoc _ (base j),← sq] at t
  exact t

#print axioms rel
#print axioms grad_eq
#print axioms first
#print axioms curve_at

end YMCS.Marked.FiniteLevel.Flow
