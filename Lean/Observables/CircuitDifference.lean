import CircuitShift

/-!
# Removing a nonnegative exponential cannot hide a periodic variation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

def step (x : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (n+1) - (x:ℂ)*f n

def Flat (f : ℕ → ℂ) := ∀ n, f (n+1) = f n

lemma Rank.step (a : Rank m f) (x : ℝ) : Rank m (Circuit.step x f) := by
  obtain ⟨c,w,r⟩ := a
  refine ⟨c,w,fun n => ?_⟩
  simp only [Circuit.step,mul_sub,sum_sub_distrib,mul_left_comm _ (x:ℂ),← mul_sum,r n,mul_zero,sub_zero]
  simpa only [Nat.add_right_comm n 1] using r (n+1)

lemma step_periodic (e : Function.Periodic f p) (x : ℝ) :
    Function.Periodic (step x f) p := by
  intro n
  simp only [step,Nat.add_right_comm n p 1,e _]

lemma Flat.value (a : Flat f) (n : ℕ) : f n = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (a n).trans ih

lemma geometric_diff (h : Flat (step x f)) (n : ℕ) :
    f (n+1) - f n = (x:ℂ)^n * (f 1 - f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := h n
    unfold step at s
    rw [pow_succ',mul_assoc,← ih]
    linear_combination s

theorem step_flat (e : Function.Periodic f p) (b : 0 < p) (g : 0 ≤ x)
    (h : Flat (step x f)) : Flat f := by
  have t : 0 < ∑ j ∈ range p, x^j := sum_pos' (fun _ _ => pow_nonneg g _)
    ⟨0,mem_range.mpr b,by simp⟩
  have u : (∑ j ∈ range p, (x:ℂ)^j) ≠ 0 := by
    exact_mod_cast t.ne'
  have a := sum_congr (s₁:=range p) rfl (fun j _ => geometric_diff h j)
  rw [sum_range_sub,← sum_mul] at a
  have z : f p = f 0 := by simpa using e 0
  rw [z,sub_self] at a
  have w := (mul_eq_zero.mp a.symm).resolve_left u
  intro n
  rw [← sub_eq_zero,geometric_diff h,w,mul_zero]

theorem Rank.constant (a : Rank m f) (e : Function.Periodic f p) (b : 0 < p)
    {z : ℂ} (v : ∀ n, 0 < n → n ≤ m+1 → f n = z) : ∀ n, f n = z := by
  have w := (a.step 1).zero (step_periodic e _) b (fun n u l => by
    simp [Circuit.step,v _ (by omega : 0 < n+1) (by omega),v n u (by omega)])
  have g : Flat f := fun n => sub_eq_zero.mp (by simpa [Circuit.step] using w n)
  exact fun n => (g.value n).trans ((g 0).symm.trans (v 1 one_pos (by omega)))

#print axioms Rank.step
#print axioms step_periodic
#print axioms Flat.value
#print axioms geometric_diff
#print axioms step_flat
#print axioms Rank.constant

end YMCS.Marked.Corner.Circuit
