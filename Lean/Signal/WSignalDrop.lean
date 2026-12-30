import WSignalAdjacent
/-!
# An interior gain bounds every earlier one-step decrease on a finite interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {n u v j : ℕ} {γ : ℝ} {f : ℕ → ℝ}
    (h : ∀ x, x+2 < n → 2*f (x+1) ≤ f x + f (x+2))

include h in
lemma weaker (a : j ≤ v) (d : v+1 < n) :
    f v - f (v+1) ≤ f j - f (j+1) := by
  induction v, a using Nat.le_induction with
  | base => exact le_rfl
  | succ x l ih =>
    exact (show f (x+1) - f (x+2) ≤ f x - f (x+1) by
      linarith only [h x (by omega)]).trans (ih (by omega))

include h in
lemma compare_drop (a : j ≤ u) (b : u ≤ v) (d : v < n) :
    f u - f v ≤ ((v:ℝ)-u)*(f j-f (j+1)) := by
  induction v, b using Nat.le_induction with
  | base => simp
  | succ x l ih =>
    have e := weaker h (a.trans l) (by omega)
    rw [Nat.cast_succ]
    linarith only [ih (by omega),e]

include h in
theorem slope_early (e : 0 < γ) (p : u < n/2) (g : γ < f u-f (n/2)) (a : j ≤ u) :
    2*γ < n*(f j - f (j+1)) := by
  have x := g.trans_le (compare_drop h a p.le (by omega))
  have v : 0 < f j - f (j+1) :=
    pos_of_mul_pos_right (e.trans x) (sub_nonneg.mpr (by exact_mod_cast p.le))
  have z : (2:ℝ) * (((n/2:ℕ):ℝ) - u) ≤ n := by
    linarith only [Nat.cast_nonneg (α:=ℝ) u,
      show (2:ℝ)*((n/2:ℕ):ℝ) ≤ n by exact_mod_cast (show 2*(n/2) ≤ n by omega)]
  linarith only [x,mul_le_mul_of_nonneg_right z v.le]

#print axioms weaker
#print axioms compare_drop
#print axioms slope_early
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
