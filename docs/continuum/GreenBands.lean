import FoldedModes
/-!
# Difference operators and the exact sum of the finite-range pieces
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

def delta : List Move → (Point m → ℂ) → Point m → ℂ
  | [], f, x => f x
  | p::w, f, x => delta w f x - delta w f (x + shift m p)

def multiplier : List Move → Mode m → ℂ
  | [], _ => 1
  | p::w, r => multiplier w r * symb p r

def synthesis (b : Mode m → ℂ) (x : Point m) :=
  (∑ r, b r * charOf r x) / (m:ℂ)^3

lemma delta_synthesis (b : Mode m → ℂ) (x : Point m) (w : List Move) :
    delta w (synthesis b) x = synthesis (fun r => b r * multiplier w r) x := by
  induction w generalizing x with
  | nil => simp [delta,multiplier]
  | cons p w ih =>
    rw [delta,ih,ih,synthesis,synthesis,synthesis,← sub_div,← sum_sub_distrib]
    refine congrArg (· / (m:ℂ)^3) (sum_congr rfl fun r _ => ?_)
    rw [AddChar.map_add_eq_mul,multiplier,symb]
    ring

lemma multiplier_bound (r : Mode m) (w : List Move) :
    ‖multiplier w r‖ ≤ √(stiffness r) ^ w.length := by
  induction w with
  | nil => simp [multiplier]
  | cons p w ih =>
    rw [multiplier,norm_mul,List.length_cons,pow_succ]
    exact mul_le_mul ih (symb_bound p r) (norm_nonneg _) (by positivity)

lemma origin_zero {w : List Move} (h : w ≠ []) :
    multiplier w (0 : Mode m) = 0 := by
  have e := multiplier_bound (0 : Mode m) w
  rw [(stiff_zero _).mpr rfl,Real.sqrt_zero,zero_pow (by simpa using h : w.length ≠ 0)] at e
  exact norm_le_zero_iff.mp e

def squareSymbol (r : Mode m) : ℂ := 1 / (stiffness r:ℂ)^2
def band (j : ℕ) (r : Mode m) : ℝ := (Shell.piece j).eval (stiffness r / 12) / 144

theorem synth_square : (square : Point m → ℂ) = synthesis squareSymbol := by
  funext x
  unfold square synthesis
  refine congrArg (· / (m:ℂ)^3) (sum_congr rfl fun r _ => ?_)
  rw [squareSymbol,greenTerm]
  ring

theorem band_sum {r : Mode m} (h : r ≠ 0) :
    HasSum (fun j => (band j r : ℂ)) (squareSymbol r) := by
  have d := stiff_pos r h
  have z := Shell.resolution (show 0 < stiffness r / 12 by positivity)
    (by linarith [(stiffness_range r).2])
  have e : HasSum (fun j => band j r) (1/(stiffness r)^2) := by
    rw [show (fun j => band j r) = fun j => ((stiffness r/12)^2 *
      (Shell.piece j).eval (stiffness r/12)) / (stiffness r)^2 from ?_]
    · exact z.div_const _
    funext j
    unfold band
    field_simp
    ring
  simpa only [squareSymbol,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow] using
    (Complex.hasSum_ofReal.mpr e)

theorem delta_sum {w : List Move} (h : w ≠ []) (x : Point m) :
    HasSum (fun j => delta w (synthesis (fun r => (band j r : ℂ))) x) (delta w square x) := by
  rw [synth_square,delta_synthesis]
  simp_rw [delta_synthesis,synthesis]
  apply HasSum.div_const
  apply hasSum_sum
  intro r _
  by_cases e : r = 0
  · subst r
    simp only [origin_zero h,mul_zero,zero_mul]
    exact hasSum_zero
  exact ((band_sum e).mul_right _).mul_right _

#print axioms multiplier_bound
#print axioms delta_sum

end YMCS.Torus.ParityClover.Grid.Cube
end
