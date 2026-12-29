import TileLeg
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}


lemma ray_step (i : Axis) (n : ℕ) (g : Site M → ℝ) (x : Site M) :
    ray (n+1) i g x = ray n i g (x+d M i) + g x := by
  simp only [ray_eq,Finset.sum_apply,sum_range_succ',shift,zero_smul,add_zero]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [succ_nsmul,add_comm (p • d M i),add_assoc]

lemma strip_step (h : ∀ e, op.d (F e) 1 ≤ a)
    (z₁ : PairBound c (elbow F x i 1 j m) (elbow F x j m i 1)
      t ((1+(m:ℝ))*a) r)
    (z₂ : PairBound c (elbow F (x+d M i) i n j m) (elbow F (x+d M i) j m i n)
      u ((n+(m:ℝ))*a) (n*r)) :
    PairBound c (elbow F x i (n+1) j m) (elbow F x j m i (n+1))
      (u+t) (((n+1:ℕ)+(m:ℝ))*a) ((n+1:ℕ)*r) := by
  have g₁ := (PairBound.same c (h (x,i))).times z₂
  have g₂ := z₁.times (PairBound.same c (leg_near h (x+d M i+m • d M j) i n))
  rw [zero_add,zero_add,show a+((n:ℝ)+m)*a = ((n:ℝ)+1+m)*a by ring] at g₁
  rw [add_zero,add_zero,show (1+(m:ℝ))*a+n*a = ((n:ℝ)+1+m)*a by ring] at g₂
  simp only [elbow,one_smul,leg_one] at g₁ g₂
  rw [← mul_assoc] at g₁
  rw [mul_assoc (F (x,i))] at g₂
  have z₀ := g₁.chain g₂
  simp only [elbow,leg_succ,succ_nsmul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [add_comm (n • d M i),← add_assoc x (d M i),add_right_comm x (m • d M j) (d M i),
    ← mul_assoc (leg F x j m)]
  simpa only [add_mul,one_mul] using z₀

theorem strips (h : ∀ e, op.d (F e) 1 ≤ a) (g : Site M → ℝ)
    (z₁ : ∀ p : ℕ, p < n → ∀ y : Site M, y = x+p • d M i →
      PairBound c (elbow F y i 1 j m) (elbow F y j m i 1) (g y) ((1+(m:ℝ))*a) r) :
    PairBound c (elbow F x i n j m) (elbow F x j m i n)
      (ray n i g x) ((n+(m:ℝ))*a) (n*r) := by
  induction n generalizing x with
  | zero =>
    simpa [elbow,leg_zero,ray_eq] using PairBound.same c (leg_near h x j m)
  | succ n ih =>
    rw [ray_step]
    refine strip_step h (z₁ 0 (by omega) x (by simp)) (ih ?_)
    intro p hp y hy
    exact z₁ (p+1) (by omega) y (by rw [hy,succ_nsmul,add_comm (p • d M i),add_assoc])

end
end YMCS.Torus.Squares
