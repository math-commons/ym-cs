import LevelReal
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

lemma PositiveSum.tensor {A B : ℕ → ℝ} (a : PositiveSum A) (b : PositiveSum B) :
    PositiveSum (fun n => A n * B n) := by
  obtain ⟨α,e,O,j,v⟩ := a
  obtain ⟨β,f,P,k,w⟩ := b
  refine ⟨α × β,inferInstance,fun i => O i.1*P i.2,
    fun i => mul_nonneg (j _) (k _),?_⟩
  intro n h
  dsimp only
  rw [v n h,w n h,Fintype.sum_prod_type,Finset.sum_mul_sum]
  simp only [mul_pow]

lemma AxisTrace.add {A B : ℕ → ℝ} (a : AxisTrace A) (b : AxisTrace B) :
    AxisTrace (fun n => A n + B n) := by
  intro w
  obtain ⟨X,v,c⟩ := a w
  obtain ⟨Y,u,d⟩ := b 0
  refine ⟨fun i n => X i n * Y i n,fun i => (v i).tensor (u i),?_⟩
  intro n h
  have z := (c _ h).mul (d _ h)
  simp only [← Real.exp_add,mul_zero,sub_zero] at z
  dsimp only
  rw [show A n + B n - n*w = A n - n*w + B n by ring]
  exact z

end
end YMCS.Torus.ShortTrace
