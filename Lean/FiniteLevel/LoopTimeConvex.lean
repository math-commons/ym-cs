import LoopTimeDifference
/-!
# Midpoint convexity at every lattice separation, with both lattice parities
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

def Room (N : Shape) (w : Tape ℤ) (R : ℤ) : Prop :=
  ∀ d : ℤ, |d| ≤ R → Front N (move d w)

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {R : ℤ} {w : Tape ℤ}

lemma even_odd_form (a : EvenBox N) (b : 1 ≤ β)
    {ι : Type} [Fintype ι] (W : ι → Tape ℤ) (h : ∀ i, Front N (W i))
    {d : ℤ} (p : d = 0 ∨ d = 1) :
    LinkRP.formPositive (fun i j => pair β l C (W j) (move d (W i))) := by
  rcases p with rfl|rfl
  · simp only [move_zero]
    exact site_form _ _ a b _ h
  exact shifted_form _ _ a b _ h

lemma offset (w : Tape ℤ) (x y s : ℤ) :
    (pair β l C (move x w) (move s (move y w))).re = echo β l C w (x+y+s) := by
  rw [move_move,pair_move,add_assoc,echo]

theorem echo_mid (a : EvenBox N) (b : 1 ≤ β) (p : Room N w R)
    {t h : ℤ} (x : |t| ≤ R) (y : |t+h+h| ≤ R) :
    2 * echo β l C w (t+h) ≤ echo β l C w t + echo β l C w (t+h+h) := by
  rw [abs_le] at x y
  let m := t / 2
  let W := ![move m w,move (m+h) w]
  have s (i : Fin 2) : Front N (W i) := by
    fin_cases i
    · exact p m (abs_le.mpr (by dsimp [m]; omega))
    · exact p (m+h) (abs_le.mpr (by dsimp [m]; omega))
  have u : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have k := midpoint (even_odd_form l C a b W s u)
  change 2 * (pair β l C (move m w) (move (t%2) (move (m+h) w))).re ≤
    (pair β l C (move m w) (move (t%2) (move m w))).re +
    (pair β l C (move (m+h) w) (move (t%2) (move (m+h) w))).re at k
  simp only [offset] at k
  rw [show m+(m+h)+t%2 = t+h by dsimp [m]; omega,
      show m+m+t%2 = t by dsimp [m]; omega,
      show m+h+(m+h)+t%2 = t+h+h by dsimp [m]; omega] at k
  exact k

#print axioms even_odd_form
#print axioms offset
#print axioms echo_mid

end YMCS.Torus.WilsonLoop.Time
