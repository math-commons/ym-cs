import SpatialCost

/-!
# Products and absolutely convergent series of spatial kernels
-/

namespace YMCS.KernelRows
open SpatialCost AbsoluteSeries Finset Matrix
noncomputable section
variable {I M : Type*} [Fintype I] [AddCommMonoid M]

def Rows (g : Geometry I M) (A : Matrix I I (AbsoluteSeries.A M)) (C : ℝ) : Prop :=
  ∀ i, ∑ j, cost (g.edge i j) (A i j) ≤ C

variable {g : Geometry I M} {A B : Matrix I I (AbsoluteSeries.A M)} {a b : ℝ}

theorem mono (ha : Rows g A a) (h : a ≤ b) : Rows g A b :=
  fun i => (ha i).trans h

theorem pair (ha : Rows g A a) (hb : Rows g B b) : Rows g (A+B) (a+b) := by
  intro i
  refine le_trans ?_ (add_le_add (ha i) (hb i))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => addCost (g.edge i j) (A i j) (B i j)

theorem zero (g : Geometry I M) : Rows g 0 0 := by
  intro i
  simp [zeroCost]

theorem one [DecidableEq I] (g : Geometry I M) : Rows g 1 1 := by
  intro i
  rw [sum_eq_single i]
  · rw [one_apply_eq,oneCost,g.plain]
  · intro j _ h
    rw [one_apply_ne (Ne.symm h),zeroCost]
  · simp

theorem assemble {L : Type*} (s : Finset L) (T : L → Matrix I I (AbsoluteSeries.A M))
    (f : L → ℝ) (h : ∀ i ∈ s, Rows g (T i) (f i)) : Rows g (∑ i ∈ s, T i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero g
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact pair (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scale (ha : Rows g A a) (t : ℝ) : Rows g (t • A) (|t| * a) := by
  intro i
  simpa only [Matrix.smul_apply,scaleCost,mul_sum]
    using mul_le_mul_of_nonneg_left (ha i) (abs_nonneg t)

theorem product (ha : Rows g A a) (hb : Rows g B b) (nn : 0 ≤ b) :
    Rows g (A*B) (a*b) := by
  intro i
  calc
    _ ≤ ∑ k, ∑ j, cost (g.edge i j) (A i j) * cost (g.edge j k) (B j k) := by
      apply sum_le_sum
      intro k _
      rw [Matrix.mul_apply]
      exact (sumCost _ _ _).trans (sum_le_sum fun j _ =>
        SpatialCost.multiply _ _ _ (g.join i j k) _ _)
    _ ≤ ∑ j, cost (g.edge i j) (A i j) * b := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb j) (nonneg _ _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ha i) nn

theorem power [DecidableEq I] (ha : Rows g A a) (nn : 0 ≤ a) (n : ℕ) :
    Rows g (A^n) (a^n) := by
  induction n with
  | zero => simpa using one g
  | succ n ih => rw [pow_succ,pow_succ]; exact product ih ha nn

theorem atEntry (ha : Rows g A a) (i j : I) : cost (g.edge i j) (A i j) ≤ a :=
  (single_le_sum (f := fun k => cost (g.edge i k) (A i k)) (fun _ _ => nonneg _ _)
    (mem_univ j)).trans (ha i)

theorem norms (ha : Rows g A a) (i j : I) : ‖A i j‖ ≤ a :=
  (boundNorm _ _).trans (atEntry ha i j)

theorem series {L : Type*} {T : L → Matrix I I (AbsoluteSeries.A M)} {f : L → ℝ}
    (p : HasSum f a) (h : ∀ n, Rows g (T n) (f n)) :
    ∃ V, HasSum T V ∧ Rows g V a := by
  let V := Matrix.of fun i j => ∑' n, T n i j
  have s (i j : I) := p.summable.of_norm_bounded
    (f := fun n => T n i j) (fun n => norms (h n) i j)
  refine ⟨V,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Matrix.sum_apply]
    exact (s i j).hasSum
  · intro i
    have sc (j : I) : Summable (fun n => cost (g.edge i j) (T n i j)) :=
      Summable.of_nonneg_of_le (fun _ => nonneg _ _) (fun n => atEntry (h n) i j) p.summable
    calc
      _ ≤ ∑ j, ∑' n, cost (g.edge i j) (T n i j) :=
        sum_le_sum fun j _ => sumLimit _ (s i j).hasSum (sc j).hasSum
          (fun _ => nonneg _ _) (fun _ => le_rfl)
      _ = ∑' n, ∑ j, cost (g.edge i j) (T n i j) := by
        rw [Summable.tsum_finsetSum (fun j _ => sc j)]
      _ ≤ _ := ((summable_sum (fun j _ => sc j)).tsum_le_tsum (fun n => h n i)
        p.summable).trans_eq p.tsum_eq

end
end YMCS.KernelRows
