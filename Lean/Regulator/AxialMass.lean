import AxialStrip


open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Axial

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)
variable (A S : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M)

variable (v w : Row M)
lemma plus : mass l r x (v+w) ≤ mass l r x v + mass l r x w := by
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

lemma times {a : ℝ} (e : 0 ≤ a) : mass l r x (a • v) = a * mass l r x v := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg e,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma line_sum (f : ℕ → Row M) (k : ∀ j < n, mass l r x (f j) ≤ c) :
    mass l r x (∑ j ∈ range n, f j) ≤ n*c := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (plus _ _ _).trans (add_le_add (ih fun j e => k j (by omega)) (k n (by omega)))

lemma mixed {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1) (f : mass l r x v ≤ c) (g : mass l r x w ≤ c) :
    mass l r x ((1-a) • v + a • w) ≤ c := by
  refine (plus _ _ _).trans ?_
  rw [times _ _ (sub_nonneg.mpr k),times _ _ h]
  exact (add_le_add (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr k))
    (mul_le_mul_of_nonneg_left g h)).trans_eq (by ring)

lemma axis_dist (u : n ≤ l.val) :
    dist (scaledSite l x) (scaledSite l (go x i n)) ≤ 1 := by
  have f (n : ℕ) : dist (scaledSite l x) (scaledSite l (go x i n)) ≤ n*(1/l.val) := by
    induction n with
    | zero => simp [go]
    | succ n ih =>
      rw [endAt,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (unit_step _ _))
  exact (f n).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast u :
    (n:ℝ) ≤ l.val) (by positivity)).trans_eq (by field_simp))

lemma near (u : n ≤ l.val) :
    dist (scaledSite l x) (scaledSite l (go (floorAt l x i) i n)) ≤ 2 := by
  have j := axis_dist (floorAt l x i) i (pos l x i) (residue l M x i).isLt.le
  rw [beginAt,dist_comm] at j
  exact (dist_triangle _ _ _).trans ((add_le_add j (axis_dist _ i n u)).trans (by norm_num))

include hr in
lemma moved {n : ℕ} (u : n ≤ l.val) (p : mass l r (go (floorAt l x i) i n) v ≤ c) :
    mass l r x v ≤ Real.exp (r*2)*c :=
  (shift hr _ _ _ (near x i n u)).trans (mul_le_mul_of_nonneg_left p (by positivity))

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
