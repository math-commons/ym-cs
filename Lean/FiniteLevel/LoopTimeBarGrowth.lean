import LoopTimeBarInitial
/-!
# Linear growth of the signed defect from one face, including odd lengths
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable {f : ℕ → ℝ} {w : ℕ}
lemma even_growth (h : f 0 = 1) (p : 2*f 1 ≤ f 0 + f 2)
    (v : ∀ a, a+2 ≤ w → 2*f (2*(a+1)) ≤ f (2*a)+f (2*(a+2))) (q : n ≤ w) :
    1 - f (2*n) ≤ 2*(n:ℝ) * (1 - f 1) := by
  have y (a : ℕ) (z : a+1 ≤ w) : f (2*a) - f (2*(a+1)) ≤ 2*(1-f 1) := by
    induction a with
    | zero => norm_num; linarith
    | succ a ih => linarith only [ih (by omega),v a (by omega)]
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega),y n q]

lemma adjacent_growth (h : f 0 = 1) (s : ∀ i, |f i| ≤ 1)
    (v : ∀ a, a+3 ≤ w → 2*drop f (a+1) ≤ drop f a + drop f (a+2))
    (q : n+1 ≤ w) (b : 2 ≤ w) :
    drop f n ≤ 2*(1-f 1) + 4*n / ((w:ℝ)-1) := by
  let g (i : ℕ) := drop f i - 4*i / ((w:ℝ)-1)
  have h₀ : g 0 ≤ 2*(1-f 1) := by
    norm_num [g,drop,h]
    linarith only [(abs_le.mp (s 2)).2]
  have h₁ : g (w-1) ≤ 2*(1-f 1) := by
    have t : 1 < (w:ℝ) := by exact_mod_cast b
    have e : 4*((↑(w-1:ℕ)):ℝ) / ((w:ℝ)-1) = 4 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,mul_div_cancel_right₀ _ (by linarith)]
    unfold g
    rw [e]
    unfold drop
    linarith only [(abs_le.mp (s (2*(w-1)))).2,(abs_le.mp (s (2*(w-1)+1))).1,
      (abs_le.mp (s (2*(w-1+1)))).2,(abs_le.mp (s 1)).2]
  have d (k : ℕ) (u : k+2 ≤ w-1) : 2*g (k+1) ≤ g k+g (k+2) := by
    unfold g
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [v k (by omega)]
  exact sub_le_iff_le_add.mp (midpoint_maximum g h₀ h₁ d n (by omega))

end Bar

#print axioms Bar.even_growth
#print axioms Bar.adjacent_growth

end YMCS.Torus.WilsonLoop.Time
