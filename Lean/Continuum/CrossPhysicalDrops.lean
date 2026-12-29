import CrossPhysicalGap

/-!
# A gap from consecutive differences, independent of additive constants

This direction uses only the positive Laplace law of the limiting
reflected correlation. Cutoff readings need converge only after taking
differences over a common physical time increment.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

open MeasureTheory Strip
variable {ν : Measure ℝ} [IsFiniteMeasure ν]

def dropAt (g : ℝ → ℝ) (n : ℕ) := g (n+1) - g (↑(n+1:ℕ)+1)

def DecayStep (g : ℝ → ℝ) (M : ℝ) :=
  ∀ n : ℕ, dropAt g (n+1) ≤ exp (-M) * dropAt g n

omit [IsFiniteMeasure ν] in
lemma laplace_nonneg (a : Laplace ν g) (b : 0 ≤ t) : 0 ≤ g t := by
  rw [a.rep _ b]
  exact integral_nonneg fun _ => (exp_pos _).le

lemma drop_integral (a : Laplace ν g) (n : ℕ) :
    dropAt g n = ∫ x, exp (-((n:ℝ)+1)*x) - exp (-(↑(n+1:ℕ)+1)*x) ∂ν := by
  rw [dropAt,a.rep _ (by positivity),a.rep _ (by positivity),
    ← integral_sub (a.finite (by positivity)) (a.finite (by positivity))]

lemma drop_point (n : ℕ) (x : ℝ) (b : 0 ≤ x) :
    0 ≤ exp (-((n:ℝ)+1)*x) - exp (-(↑(n+1:ℕ)+1)*x) := by
  rw [sub_nonneg,exp_le_exp]
  push_cast
  nlinarith

lemma drop_nonneg (a : Laplace ν g) (n : ℕ) : 0 ≤ dropAt g n := by
  rw [drop_integral a]
  exact integral_nonneg_of_ae (a.positive.mono fun x h => drop_point n x h)

lemma drop_from_gap (a : Laplace ν g) (b : ν (Set.Ioo 0 M) = 0) : DecayStep g M := by
  intro n
  rw [drop_integral a,drop_integral a,← integral_const_mul]
  have e (i : ℕ) := (a.finite (show (0:ℝ) ≤ i+1 by positivity)).sub
    (a.finite (show (0:ℝ) ≤ ↑(i+1:ℕ)+1 by positivity))
  refine integral_mono_ae (e (n+1)) ((e n).const_mul _) ?_
  have v : ∀ᵐ x ∂ν, x ∉ Set.Ioo (0:ℝ) M := compl_mem_ae_iff.mpr b
  filter_upwards [a.positive,v] with x p h
  rcases p.eq_or_lt with z|z
  · subst x
    simp
  have m := le_of_not_gt (show ¬x < M from fun j => h ⟨z,j⟩)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg m)) (drop_point n x p))
  rw [mul_sub,← exp_add,← exp_add]
  push_cast
  congr 2 <;> ring

lemma DecayStep.iterate (a : DecayStep g M) (n i : ℕ) :
    dropAt g (n+i) ≤ exp (-(n:ℝ)*M) * dropAt g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add]
    refine (a _).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← exp_add]
    push_cast
    congr 2
    ring

lemma sum_drops (g : ℝ → ℝ) (n k : ℕ) :
    ∑ i ∈ range k, dropAt g (n+i) = g (n+1) - g (↑(n+k:ℕ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,dropAt,← Nat.add_assoc]
    ring

theorem gap_from_drop (a : Laplace ν g) (b : DecayStep g M) : ν (Set.Ioo 0 M) = 0 := by
  apply a.samples_iff.mp
  intro n k
  rcases le_total n k with h|h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have e := sum_le_sum (s:=range j) (fun i _ => b.iterate n i)
    rw [sum_drops,← mul_sum] at e
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have v := sum_drops g 0 j
    simp only [zero_add,Nat.cast_zero] at v
    rw [v]
    exact sub_le_self _ (laplace_nonneg a (by positivity))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have p := sum_nonneg (s:=range j) (fun i _ => drop_nonneg a (k+i))
  rw [sum_drops] at p
  exact (by linarith : g (↑(k+j:ℕ)+1) - g (k+1) ≤ 0).trans
    (mul_nonneg (exp_pos _).le (laplace_nonneg a one_pos.le))

theorem step_iff_gap (a : Laplace ν g) : DecayStep g M ↔ ν (Set.Ioo 0 M) = 0 :=
  ⟨gap_from_drop a,drop_from_gap a⟩

theorem cutoff_drops {α : Type} {H : Filter α} [H.NeBot] {v : α → ℝ} {D : α → ℕ → ℝ}
    (a : Laplace ν g) (s : Tendsto v H (𝓝 M))
    (w : ∀ n, Tendsto (fun i => D i n) H (𝓝 (dropAt g n)))
    (p : ∀ n, ∀ᶠ i in H, D i (n+1) ≤ exp (-v i) * D i n) : ν (Set.Ioo 0 M) = 0 := by
  refine gap_from_drop a fun n => ?_
  exact le_of_tendsto_of_tendsto (w _) (s.neg.rexp.mul (w n)) (p n)

/-- Even the continuity requirement on the limiting family may be
imposed on differences. The positive target measure is used only at x. -/
theorem dense_drops {α ι E : Type*} [TopologicalSpace E] {H : Filter α} [H.NeBot]
    {u : ι → E} {G : E → ℝ → ℝ} {v : α → ℝ} {D : ι → α → ℕ → ℝ}
    (a : DenseRange u) (c : ∀ n, Continuous (fun x => dropAt (G x) n))
    (s : Tendsto v H (𝓝 M))
    (w : ∀ j n, Tendsto (fun i => D j i n) H (𝓝 (dropAt (G (u j)) n)))
    (p : ∀ j n, ∀ᶠ i in H, D j i (n+1) ≤ exp (-v i) * D j i n)
    (x : E) (b : Laplace ν (G x)) : ν (Set.Ioo 0 M) = 0 := by
  refine gap_from_drop b fun n => ?_
  have d := isClosed_le (c (n+1)) ((c n).const_mul (exp (-M)))
  refine closure_minimal (s:=Set.range u) ?_ d (a x)
  rintro _ ⟨j,rfl⟩
  exact le_of_tendsto_of_tendsto (w j _) (s.neg.rexp.mul (w j n)) (p j n)

end YMCS.Five.Exterior.Slab
