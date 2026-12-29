import LevelShellsCompare
/-!
# Sufficient one-sided locality estimates for reviewer finding A-2

The constants in the resulting budget are independent of the height and level.
The two per-shape estimates are hypotheses on the combined shell.
-/
set_option autoImplicit false
noncomputable section
open Real
open YMCS.Torus YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
namespace YMCS.Level.PureGuard.Shells

lemma referee_tail {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    exp (-(c*x)) ≤ 24 / c^4 / x^4 := by
  have a := Real.pow_div_factorial_le_exp (c*x) (by positivity) 4
  norm_num [Nat.factorial] at a
  rw [Real.exp_neg, ← one_div, div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [mul_pow] at a
  linarith only [a]

theorem referee_budget {D θ : ℝ} {k : ℕ} {l : ℕ+}
    (g : Grid D θ k l.val) (j : ℕ) {Q : Shape3 → Prop} {R : Shape3}
    (u : Standard Q) (e : Q R) {C c p F G : ℝ} (nn : 0 ≤ C) (pos : 0 < c)
    (top : F ≤ Drift.vol (site g.scheme R j) * (p + C * exp (-(c*(l.val:ℝ)^j))))
    (base : Drift.vol (site g.scheme big j) * (p - C * exp (-(c*(l.val:ℝ)^j))) ≤ G) :
    F - FiveBox.vol R / 8 * G ≤ budgetAt g R (48*C/c^4) j := by
  let x := (l.val:ℝ)^j
  let V := Drift.vol (site g.scheme R j)
  have v : 0 ≤ V := by unfold V Drift.vol; positivity
  have w : 0 ≤ FiveBox.vol R / 8 := by unfold FiveBox.vol; positivity
  have eq : FiveBox.vol R / 8 * Drift.vol (site g.scheme big j) = V := by
    unfold V
    rw [Extract.volume_box g.scheme u u.center, Extract.volume_box g.scheme u e]
    norm_num [FiveBox.vol,big]
    ring
  have lower := mul_le_mul_of_nonneg_left base w
  rw [← mul_assoc,eq] at lower
  calc
    _ ≤ V * (p + C * exp (-(c*x))) - V * (p - C * exp (-(c*x))) :=
      sub_le_sub top lower
    _ = (2*C*V) * exp (-(c*x)) := by ring
    _ ≤ (2*C*V) * (24 / c^4 / x^4) :=
      mul_le_mul_of_nonneg_left (referee_tail pos (by unfold x; positivity)) (by positivity)
    _ = budgetAt g R (48*C/c^4) j := by unfold budgetAt V x; ring

#print axioms referee_tail
#print axioms referee_budget
end YMCS.Level.PureGuard.Shells
