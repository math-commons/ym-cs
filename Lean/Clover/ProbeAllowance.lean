import ProbeRoute
/-!
# An explicit radius and the exponential error allowed by the last return
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

def order (S : ℝ) := ⌈S/2⌉₊
def radius (M : Shape) (β S : ℝ) := exp (-8) / ((S+1) * (rate M β + 2))

lemma radius_pos (M : Shape) (hβ : 0 ≤ β) (hS : 0 ≤ S) : 0 < radius M β S := by
  unfold radius rate
  positivity

lemma cost_power (M : Shape) (hβ : 0 ≤ β) (hS : 0 ≤ S) :
    ((order S).factorial:ℝ) * ((rate M β + 2)*radius M β S)^(order S) ≤ exp (-(4*S)) := by
  have hq : 0 ≤ rate M β := by unfold rate; positivity
  have hh := radius_pos M hβ hS
  have ha : (order S:ℝ) ≤ S+1 := by
    unfold order
    linarith only [hS,Nat.ceil_lt_add_one (by positivity : 0 ≤ S/2)]
  have hc : (order S:ℝ) * ((rate M β + 2)*radius M β S) ≤ exp (-8) := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (rate M β + 2)*radius M β S)).trans ?_
    rw [← mul_assoc,radius, mul_div_cancel₀ _ (by positivity)]
  have f : ((order S).factorial:ℝ) ≤ (order S:ℝ) ^ order S :=
    by exact_mod_cast Nat.factorial_le_pow (order S)
  refine (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ ((rate M β + 2)*radius M β S)^(order S))).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hc _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,order]
  linarith only [Nat.le_ceil (S/2)]

lemma cost (hβ : 0 ≤ β) (hS : 0 ≤ S) (hW : exp (-S) ≤ weight M β) :
    price M β (radius M β S) (order S) ≤ exp (2-3*S) := by
  have w := weight_pos M β
  unfold price
  refine (mul_le_mul (div_le_div_of_nonneg_left (exp_pos 2).le (exp_pos _) hW)
    (cost_power M hβ hS) (by have := radius_pos M hβ hS; unfold rate; positivity)
    (by positivity)).trans ?_
  rw [← Real.exp_sub,← Real.exp_add, Real.exp_le_exp]
  linarith

lemma gain (hS : 0 ≤ S) :
    (2:ℝ)^(order S) - 1 ≤ exp (S/2+1) := by
  have e : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (sub_le_self _ zero_le_one).trans
    ((pow_le_pow_left₀ (by norm_num) e _).trans ?_)
  rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ S/2)).le

#print axioms cost
#print axioms gain

end Probe
end YMCS.Level.PureGuard

