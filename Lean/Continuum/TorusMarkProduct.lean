import TorusMarkCenter
/-! Power losses for arbitrary lists of centered clovers, covered uniformly by the same subtraction bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


theorem field_bound (t : 0 < a) (u : 0 < g) (k : ℤ) (h : ∀ i, 4 ≤ (M i).val)
    (U : Field N) (p : Label) (x : Site N) (y : Site M) :
    ‖(Y (beta g a) U x p - target (beta g a) k p y)/(a:ℂ)^3‖ ≤ 4/(g*a^4) := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg t.le]
  refine (div_le_div_of_nonneg_right (subtract_bound (show 0 ≤ beta g a by
    unfold beta; positivity) k h U p x y) (by positivity : 0 ≤ a^3)).trans_eq ?_
  unfold beta
  field_simp

theorem product_bound (t : 0 < a) (u : 0 < g) (k : ℤ) (h : ∀ i, 4 ≤ (M i).val)
    (p : Fin n → Label) (x : Fin n → Site N) (y : Fin n → Site M) (U : Field N) :
    ‖∏ i, ((Y (beta g a) U (x i) (p i) - target (beta g a) k (p i) (y i))/(a:ℂ)^3)‖ ≤
      (4/g)^n / a^(4*n) := by
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => field_bound t u k h U (p i) (x i) (y i))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← div_div,div_pow,← pow_mul]

theorem centered_bound (t : 0 < a) (u : 0 < g) (k : ℤ) (h : ∀ i, 4 ≤ (N i).val)
    (p : Fin n → Label) (x : Fin n → Site N) (U : Field N) :
    ‖∏ i, localQ a (beta g a) k (p i) (x i) U‖ ≤ (4/g)^n / a^(4*n) :=
  product_bound t u k h p x x U

theorem reference_bound (t : 0 < a) (u : 0 < g) (k : ℤ) {m : ℕ+} (h : 4 ≤ m.val)
    (p : Fin n → Label) (x : Fin n → Site N) (U : Field N) :
    ‖∏ i, Q a (beta g a) k m (p i) (x i) U‖ ≤ (4/g)^n / a^(4*n) :=
  product_bound (M:=cube m) t u k (fun _ => h) p x (fun _ => 0) U

end YMCS.Marked.Stencil
end
