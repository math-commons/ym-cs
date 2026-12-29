import LoopTimeModify
/-!
# Exact one-link squared increment between a history and its link reflection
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

variable (β : ℝ) (l : ℕ) (C : ℕ → Spatial N)

def stepIncrement (i : ℕ) (w : Tape ℤ) :=
  expectation β l (fun U =>
    ((insertion (C i) 0).fn U - (insertion (C i) 1).fn U)^2 *
      (read C (reverse w) U * read C (move 1 w) U))

lemma plus_mean (β : ℝ) (k : ℤ) {f g : Field N → ℂ} (x : Continuous f) (y : Continuous g) :
    expectation β k f + expectation β k g = expectation β k (fun U => f U + g U) := by
  have i : Integrable (fun U => density β k U * f U) (prior N) :=
    ((density_continuous _ _).mul x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable (fun U => density β k U * g U) (prior N) :=
    ((density_continuous _ _).mul y).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [expectation,mul_add,integral_add i j,add_div]

lemma step_expansion (i : ℕ) (w : Tape ℤ) :
    stepIncrement β l C i w =
      pair β l C (put i (put i w)) (move 1 w) + pair β l C w (move 1 (put i (put i w))) -
        2 * pair β l C (put i w) (move 1 (put i w)) := by
  unfold pair moment stepIncrement
  erw [plus_mean _ _ (read_cont _ _) (read_cont _ _),← Half.factor_out,
    minus_mean _ _ ((read_cont _ _).add (read_cont _ _)) (continuous_const.mul (read_cont _ _))]
  apply congrArg (expectation _ _)
  funext U
  simp only [Pi.add_apply,Pi.mul_apply,read_append,move,reverse,put,retime_cons,read_cons,neg_zero,zero_add,Int.cast_zero,
    Int.cast_one]
  ring

lemma at_zero_pair (i : ℕ) (w : Tape ℤ) :
    pair β l C (put i (put i w)) w = pair β l C (put i w) (put i w) := by
  rw [pair_eq,pair_eq]
  apply congrArg (expectation _ _)
  funext U
  simp only [reverse,put,retime_cons,read_cons,neg_zero]
  ring

lemma front_put (i : ℕ) {w : Tape ℤ} (h : Front N w) : Front N (put i w) := by
  intro p a
  rcases List.mem_cons.mp a with rfl|q
  · exact ⟨le_rfl,by simp⟩
  exact h _ q

theorem step_identity (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) {w : Tape ℤ} (h : Front N w) :
    (stepIncrement β l C i w).re = 2 * ((pair β l C (put i (put i w)) (move 1 w)).re -
      echo β l C (put i w) 1) := by
  let v := put i (put i w)
  have q (j : Fin 2) : Front N (![w,v] j) := by
    fin_cases j
    · exact h
    exact front_put _ (front_put _ h)
  have t : pair β l C w (move 1 v) = conj (pair β l C v (move 1 w)) :=
    LinkRP.adjoint_entry (shifted_form C l a b _ q) 0 1
  unfold v at t
  rw [step_expansion,t,Complex.sub_re,Complex.add_re,Complex.conj_re,echo]
  simp [Complex.mul_re]
  ring

#print axioms plus_mean
#print axioms step_expansion
#print axioms at_zero_pair
#print axioms front_put
#print axioms step_identity

end YMCS.Torus.WilsonLoop.Time
