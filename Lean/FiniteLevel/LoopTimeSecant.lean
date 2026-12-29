import LoopTimeBuffer
/-!
# Endpoint secants for one-step tests with delayed histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {n h : ℕ} {w : Tape ℤ}

lemma endpoint_mid (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) (p : Buffer N w n)
    (k : ℕ) (u : k+2 ≤ n) :
    2 * echo β l C (put i w) (k+1) ≤
      echo β l C (put i w) k + echo β l C (put i w) (k+2) := by
  let m := (k:ℤ) / 2
  let d := (k:ℤ) % 2
  let W := ![move m (put i w),move (m+1) (put i w)]
  have s (j : Fin 2) : Front N (W j) := by
    fin_cases j
    · exact p.shifted i (r:=m) (by dsimp [m]; omega) (by dsimp [m]; omega)
    · exact p.shifted i (r:=m+1) (by dsimp [m]; omega) (by dsimp [m]; omega)
  have e := midpoint (even_odd_form l C a b W s (d:=d) (by dsimp [d]; omega))
  let v := put i w
  change 2 * (pair β l C (move m v) (move d (move (m+1) v))).re ≤
    (pair β l C (move m v) (move d (move m v))).re +
    (pair β l C (move (m+1) v) (move d (move (m+1) v))).re at e
  simp only [offset] at e
  rw [show m+(m+1)+d = k+1 by dsimp [m,d]; omega,
      show m+m+d = k by dsimp [m,d]; omega,
      show m+1+(m+1)+d = k+2 by dsimp [m,d]; omega] at e
  exact e

lemma endpoint_slope (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) (p : Buffer N w n)
    (u : h ≤ n) :
    echo β l C (put i w) 0 - echo β l C (put i w) h ≤
      h * (echo β l C (put i w) 0 - echo β l C (put i w) 1) := by
  let g := fun k : ℕ => (echo β l C (put i w) k : ℂ)
  have t (k : ℕ) (v : k+2 ≤ h) : 2 • g (k+1) ≤ g k + g (k+2) := by
    simp only [two_smul,Complex.le_def,g,Complex.add_re,Complex.ofReal_re,
      Complex.add_im,Complex.ofReal_im,and_true,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    simpa only [two_mul] using endpoint_mid l C a b i p k (v.trans u)
  have r := (Complex.le_def.mp (convex_slope g h t)).1
  simp only [g,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.sub_re,Complex.ofReal_re,Nat.cast_one,Nat.cast_zero] at r
  linarith only [r]

theorem secant (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) (p : Buffer N w n) (u : h ≤ n) :
    (n:ℝ) * (echo β l C (put i w) 0 - echo β l C (put i w) h) ≤
      h * (2 + n * (stepIncrement β l C i w).re / 2) := by
  refine (mul_le_mul_of_nonneg_left (endpoint_slope l C a b i p u) (by positivity :
    0 ≤ (n:ℝ))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_tick l C a b i p) (by positivity)

#print axioms endpoint_mid
#print axioms endpoint_slope
#print axioms secant

end YMCS.Torus.WilsonLoop.Time
