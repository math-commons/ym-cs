import PhysicalPressure
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Real
variable {N M' N' : Shape} {W : Laws N} {X Y : Laws M}
    {W' : Laws N'} {X' Y' : Laws M'} {R : Shape} {I J : Laws R}
    {p : Budget} {F B w b c : ℝ}

variable {k : ℤ} {β : ℝ} {A T θ q : ℝ} {y : Field M' → ℝ} {f : Test M'}

/-- Data for a reporting grid. The prefix and continuation are on a
reference box. Only a prefix is needed on the target. All three trace
comparisons are on the original regulator. -/
structure CompareAt (p : Budget) (N N' : Shape) (β : ℝ) (k : ℤ)
    (X Y : Laws M) (I J : Laws R) (X' Y' : Laws M') (F B w b c : ℝ) where
  large : p.large β
  before : Path p (Laws.start N β k) (Laws.start N β k) (Laws.start N β k) β X Y F
  after : Path p (Laws.start N β k) X Y F I J B
  stop : Terminal p (Laws.start N β k) I J B
  target : Physical (Laws.start N' β k) X' Y'
  weight : 0 ≤ w
  pressure : Pressure (Laws.start N β k) (Laws.start N' β k) w c
  cover : Y'.loss 1 - w*Y.loss 1 ≤ w*b

theorem Run.unrestricted (r : Run W X Y) : Run W X X := by
  induction r with
  | start => exact .start
  | step _ _ hs ih => exact .step ih (Cut.whole _ _) hs

namespace CompareAt

def price (p : Budget) (F B w b c q : ℝ) :=
  w*(log (11/7) + 2*p.R/B + b + 7*c) + p.L*q/F + (p.C/p.a + p.L)*(w*p.v)*F

variable (d : CompareAt p N N' β k X Y I J X' Y' F B w b c)
    (h : LocalTilt Y' f A θ y) (t : Tilt (Laws.start N' β k) Y' T y)
    (u : 0 ≤ θ) (s : θ ≤ 1)
    (a : A + θ*T ≤ p.L*(w*p.v*F + q/F))

include d h t u s a

/-- Conditional Chapter 5 estimate with the exact power of the two
unrestricted probabilities. -/
theorem event :
    0 < ‖Z N' β k‖ ∧ f.variation Y' / ‖Z N' β k‖ ≤
      exp (price p F B w b c q) * (f.product (Laws.start N' β k) X')^((1-θ)/2) := by
  have v := Laws.actual_positive N' β k
  have j := d.pressure.actual d.after (d.before.from_start d.large)
    d.stop v d.weight d.cover
  refine ⟨j.1,h.transfer v d.target.run (Laws.initial _ _ _) t u s j.1 ?_⟩
  rw [mul_add,← mul_div_assoc] at a
  unfold price
  linarith only [j.2,a]

/-- Normalized mass of the actual retained density after integration.
No positivity of the signed trace is needed here. -/
theorem absolute :
    0 < ‖Z N' β k‖ ∧ f.variation Y' / ‖Z N' β k‖ ≤ exp (price p F B w b c q) := by
  have v := Laws.actual_positive N' β k
  have j := d.pressure.actual d.after (d.before.from_start d.large)
    d.stop v d.weight d.cover
  have e := d.target.run
  have g := Laws.initial N' β k
  have m := (e.pairs g).1
  have pos := (f.cauchy v m)
  have small : f.product (Laws.start N' β k) X' ≤ 1 := by
    have z := e.unrestricted
    have j := f.probability z g v
    rw [Test.rare,neg_zero,exp_zero] at j
    exact mul_le_one₀ j.1 (div_nonneg (integral_nonneg (fun V =>
      mul_nonneg ((z.pairs g).1 V).right (f.lo V))) v.2.le) j.2
  have nn := (sq_nonneg _).trans (pos.trans (f.monotone v (e.pairs g).2 m))
  exact ⟨j.1,(d.event h t u s a).2.trans (mul_le_of_le_one_right
    (exp_pos _).le (rpow_le_one nn small (by linarith)))⟩

end CompareAt

end
end YMCS.Torus.Vacuum.Comparison
