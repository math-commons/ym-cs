import AbsoluteSeries
import SpinCover

/-!
# Spatial cost of a Taylor series entry on a finite box

Radii are included in the scalar coefficients. The bound on the weight
for a fixed box is used only for summability. It will not occur in the
matrix estimates.
-/

namespace YMCS.SpatialCost
open AbsoluteSeries Finset UniformSpace Filter
noncomputable section
variable {M : Type*} [AddCommMonoid M]

structure Weight (M : Type*) where
  val : M → ℝ
  unit : ∀ m, 1 ≤ val m
  finite : ∃ L : ℝ, ∀ m, val m ≤ L

variable (w : Weight M)

omit [AddCommMonoid M] in
theorem pos (m : M) : 0 ≤ w.val m := zero_le_one.trans (w.unit m)

def cost (x : A M) : ℝ := ∑' m, w.val m * ‖entry m x‖

theorem converges (x : A M) : Summable (fun m => w.val m * ‖entry m x‖) := by
  obtain ⟨L,hL⟩ := w.finite
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pos w m) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (hL m) (norm_nonneg _))
    ((absolute x).1.mul_left L)

theorem nonneg (x : A M) : 0 ≤ cost w x :=
  tsum_nonneg (fun m => mul_nonneg (pos w m) (norm_nonneg _))

theorem readAtom [DecidableEq M] (a b : M) (c : ℂ) :
    entry a (atom b c) = if b = a then c else 0 := by
  rw [atom,AbsoluteSeries.read,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

theorem atomCost (m : M) (c : ℂ) : cost w (atom m c) = w.val m * ‖c‖ := by
  classical
  rw [cost,tsum_eq_single m]
  · simp [readAtom]
  · intro a h
    simp [readAtom,Ne.symm h]

theorem zeroCost : cost w (0 : A M) = 0 := by
  have h := atomCost w (0:M) 0
  rw [atom,AddMonoidAlgebra.single_zero,Completion.coe_zero,norm_zero,mul_zero] at h
  exact h

theorem oneCost : cost w 1 = w.val 0 := by
  rw [show (1 : A M) = atom 0 1 by rw [atom,← AddMonoidAlgebra.one_def,Completion.coe_one],
    atomCost,norm_one,mul_one]

theorem addCost (x y : A M) : cost w (x+y) ≤ cost w x + cost w y := by
  unfold cost
  rw [← (converges w x).tsum_add (converges w y)]
  apply (converges w _).tsum_le_tsum _ ((converges w x).add (converges w y))
  intro m
  rw [add,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pos w m)

theorem scaleCost (x : A M) (a : ℝ) : cost w (a • x) = |a| * cost w x := by
  unfold cost
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [scale,norm_smul,Real.norm_eq_abs,mul_left_comm]

theorem sumCost {ι : Type*} (s : Finset ι) (f : ι → A M) :
    cost w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeroCost]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (addCost w ..).trans (add_le_add le_rfl ih)

theorem boundNorm (x : A M) : ‖x‖ ≤ cost w x := by
  have h := reconstruct x
  conv_lhs => rw [← h.tsum_eq]
  refine tsum_of_norm_bounded (converges w x).hasSum ?_
  intro m
  rw [norm_atom]
  exact le_mul_of_one_le_left (norm_nonneg _) (w.unit m)

theorem pass {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → A M} {y : A M} {C : ℝ}
    (t : Tendsto x l (nhds y)) (s : ∀ i, cost w (x i) ≤ C) :
    cost w y ≤ C := by
  refine Real.tsum_le_of_sum_le (fun m => mul_nonneg (pos w m) (norm_nonneg _)) ?_
  intro F
  have h : Continuous (fun z : A M => ∑ m ∈ F, w.val m * ‖entry m z‖) :=
    continuous_finsetSum _ (fun m _ => continuous_const.mul (AbsoluteSeries.continuous m).norm)
  refine le_of_tendsto ((h.tendsto y).comp t) (Eventually.of_forall fun i => ?_)
  exact ((converges w (x i)).sum_le_tsum F
    (fun m _ => mul_nonneg (pos w m) (norm_nonneg _))).trans (s i)

theorem sumLimit {ι : Type*} {x : ι → A M} {y : A M} {f : ι → ℝ} {C : ℝ}
    (h : HasSum x y) (p : HasSum f C) (nn : ∀ i, 0 ≤ f i)
    (b : ∀ i, cost w (x i) ≤ f i) : cost w y ≤ C := by
  apply pass w h
  intro F
  refine (sumCost w F x).trans ((sum_le_sum fun i _ => b i).trans ?_)
  exact (p.summable.sum_le_tsum F (fun i _ => nn i)).trans_eq p.tsum_eq

/-- A shared endpoint pays for the diameter of the product. -/
theorem multiply (v a : Weight M)
    (join : ∀ m n, w.val (m+n) ≤ v.val m * a.val n)
    (x y : A M) : cost w (x*y) ≤ cost v x * cost a y := by
  refine sumLimit w ((reconstruct x).mul_right y)
    ((converges v x).hasSum.mul_right (cost a y))
    (fun m => mul_nonneg (mul_nonneg (pos v _) (norm_nonneg _)) (nonneg a y)) ?_
  intro m
  refine sumLimit w ((reconstruct y).mul_left (atom m (entry m x)))
    ((converges a y).hasSum.mul_left (v.val m * ‖entry m x‖))
    (fun n => mul_nonneg (mul_nonneg (pos v _) (norm_nonneg _))
      (mul_nonneg (pos a _) (norm_nonneg _))) ?_
  intro n
  rw [atom_mul,atomCost,norm_mul]
  exact (mul_le_mul_of_nonneg_right (join m n)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

structure Geometry (I M : Type*) [AddCommMonoid M] where
  edge : I → I → Weight M
  plain : ∀ i, (edge i i).val 0 = 1
  join : ∀ i j k m n, (edge i k).val (m+n) ≤ (edge i j).val m * (edge j k).val n

variable {I J Y : Type*} [PseudoMetricSpace Y] (p : I → Y) (q : J → Y)

def positions (i j : I) (m : J →₀ ℕ) : Set Y :=
  insert (p i) (insert (p j) (q '' (m.support : Set J)))

variable [Finite Y] {r : ℝ}

theorem diameter (i j k : I) (m n : J →₀ ℕ) :
    Metric.diam (positions p q i k (m+n)) ≤
      Metric.diam (positions p q i j m) + Metric.diam (positions p q j k n) := by
  classical
  refine le_trans (Metric.diam_mono ?_ (Set.toFinite _).isBounded)
    (Metric.diam_union' (s := positions p q i j m) (t := positions p q j k n)
      ⟨p j,by simp [positions]⟩)
  rintro z (rfl|rfl|⟨a,h,rfl⟩)
  · simp [positions]
  · simp [positions]
  · rcases mem_union.mp (Finsupp.support_add h) with b|b
    · exact Or.inl (Or.inr (Or.inr ⟨a,b,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,b,rfl⟩))

def actual (hr : 0 ≤ r) : Geometry I (J →₀ ℕ) where
  edge i j :=
    { val := fun m => Real.exp (r * Metric.diam (positions p q i j m))
      unit := fun _ => Real.one_le_exp_iff.mpr (mul_nonneg hr Metric.diam_nonneg)
      finite := ⟨Real.exp (r * Metric.diam (Set.univ : Set Y)),
        fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Metric.diam_mono (Set.subset_univ _) (Set.toFinite _).isBounded) hr)⟩ }
  plain i := by simp [positions]
  join i j k m n := by
    simp only [← Real.exp_add,Real.exp_le_exp,← mul_add]
    exact mul_le_mul_of_nonneg_left (diameter p q i j k m n) hr

theorem atZero (hr : 0 ≤ r) (i j : I) :
    ((actual p q hr).edge i j).val 0 = Real.exp (r * dist (p i) (p j)) := by
  simp [actual,positions,Metric.diam_pair]

end
end YMCS.SpatialCost
