import MeanTrace
/-!
# Fourth power of the perimeter by averaging before the filling argument
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {W : ℕ → Shape} {b : ℕ → ℝ}
variable {D : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

lemma trace_budget {v : ℝ} {C : Spatial N}
    (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0)
    (h : size e a C ≤ v * Real.sqrt (2 * motion β 4)) :
    ‖expectation β l C.value - 1‖ ≤ v^2 * motion β 4 := by
  have i := pow_le_pow_left₀ (size_nn e a C) h 2
  rw [size_trace,mul_pow,Real.sq_sqrt (pos_motion e a)] at i
  linarith only [i]

theorem fourth (a : Ready N β (l:ℤ) 0 0) {C : Spatial N} (h : C.balanced) :
    ‖expectation β l C.value - 1‖ ≤ (C.word.length:ℝ)^4 * motion β 4 := by
  obtain ⟨d,e⟩ := even_time a.even
  exact (trace_budget e a (size_bound e a C h)).trans_eq (by ring)

def charge := 400*(4:ℝ)^4 + 24*(2^4+1)

theorem vanish (h : Refinement W b) (l : ℕ) (C : ∀ j, Spatial (W j)) (u : ℕ → ℝ)
    (a : ∀ j, 0 ≤ u j)
    (y : ∀ᶠ j in atTop, Ready (W j) (b j) (l:ℤ) 0 0 →
      ‖expectation (b j) l (C j).value - 1‖ ≤ u j * motion (b j) 4)
    (z : Tendsto (fun j => u j * (Real.log (b j) / b j)) atTop (𝓝 0)) :
    Tendsto (fun j => expectation (b j) l (C j).value) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := z.mul_const charge
  rw [zero_mul] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [y,ready h (l:ℤ) (le_refl 0),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)] with j e v f
  have m : motion (b j) 4 ≤ charge * (Real.log (b j)/b j) := by
    simpa only [charge,Nat.cast_ofNat] using motion_price 4 v.beta f v.small
  exact (e v).trans ((mul_le_mul_of_nonneg_left m (a j)).trans_eq (by ring))

theorem perimeter (h : Refinement W b) (l : ℕ) (C : ∀ j, Spatial (W j))
    (bal : ∀ᶠ j in atTop, (C j).balanced)
    (small : Tendsto (fun j => ((C j).word.length:ℝ)^4 * (Real.log (b j)/b j)) atTop (𝓝 0)) :
    Tendsto (fun j => expectation (b j) l (C j).value) atTop (𝓝 1) :=
  vanish h l C _ (fun _ => by positivity) (bal.mono fun _ r v => fourth v r) small

theorem identity (t : Converges b l D φ P) (h : Refinement W b) (i : ℕ)
    (bal : ∀ᶠ j in atTop, (D j i).balanced)
    (small : Tendsto (fun j => ((D j i).word.length:ℝ)^4 * (Real.log (b j)/b j)) atTop (𝓝 0)) :
    Joint.operator P i = 1 :=
  t.identity (perimeter h l (fun j => D j i) bal small)

#print axioms trace_budget
#print axioms fourth
#print axioms vanish
#print axioms perimeter
#print axioms identity

end YMCS.Torus.WilsonLoop.Average
