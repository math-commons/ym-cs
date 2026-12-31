import ParityProfileSelection
/-!
# Absolute convergence and preservation of the full signal under diagonal limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


namespace Profile
def bound (l : ℕ+) (C : ℝ) (b : ℕ) := C*radius l b

lemma converges (hl : 2 ≤ l.val) (C : ℝ) : Summable (bound l C) := by
  have a : 1 < (l.val:ℝ) := by exact_mod_cast (show 1 < l.val by omega)
  have y := summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity : 0 ≤ (l.val:ℝ)))
    (inv_lt_one_of_one_lt₀ a)
  have t := y.mul_left C
  simp only [inv_pow] at t
  exact t

variable {C : ℝ} {y : Array3}
lemma absolute (hl : 2 ≤ l.val) (q : ∀ b j, |y b j| ≤ 3*bound l C b)
    (j : Fin 3) : Summable (fun i => y i j) :=
  Summable.of_norm_bounded ((converges hl C).mul_left 3) (by
    intro i
    rw [Real.norm_eq_abs]
    exact q i j)

lemma sums (q : ∀ j, Summable (fun i => y i j)) :
    Tendsto (subtotal y) atTop (𝓝 (total y)) :=
  tendsto_finsetSum _ (fun j _ => (q j).hasSum.tendsto_sum_nat)

lemma close {u E : ℕ → ℝ} {x : ℕ → Array3}
    (p : Tendsto E atTop (𝓝 0)) (d : Tendsto (bound l C) atTop (𝓝 0))
    (b : ∀ i n, |u i - subtotal (x i) n| ≤ E i + bound l C n)
    (r : ∀ n j, Tendsto (fun i => x i n j) atTop (𝓝 (y n j)))
    (q : ∀ j, Summable (fun i => y i j)) :
    Tendsto u atTop (𝓝 (total y)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have e : 0 < ε/4 := by positivity
  obtain ⟨n,h,g⟩ := ((d.eventually (gt_mem_nhds e)).and
    ((Metric.tendsto_nhds.mp (sums q)) _ e)).exists
  filter_upwards [p.eventually (gt_mem_nhds e),
    Metric.tendsto_nhds.mp (partial_limit r n) _ e] with i k a
  rw [Real.dist_eq] at a g ⊢
  exact (abs_sub_le _ (subtotal (x i) n) _).trans_lt ((add_lt_add
    ((b i n).trans_lt (add_lt_add k h)) ((abs_sub_le _ _ _).trans_lt
      (add_lt_add a g))).trans_eq (by ring))

lemma close_limit {u E : ℕ → ℝ} {x : ℕ → Array3}
    (p : Tendsto E atTop (𝓝 0)) (h : Tendsto u atTop (𝓝 (total y)))
    (b : ∀ i n, |u i - subtotal (x i) n| ≤ E i + bound l C n)
    (r : ∀ n j, Tendsto (fun i => x i n j) atTop (𝓝 (y n j))) (n : ℕ) :
    |total y - subtotal y n| ≤ bound l C n := by
  have t := p.add_const (bound l C n)
  rw [zero_add] at t
  exact le_of_tendsto_of_tendsto (h.sub (partial_limit r n)).abs t
    (Eventually.of_forall fun i => b i n)

#print axioms absolute
#print axioms close
#print axioms close_limit
end Profile
end YMCS.Torus.ParityClover.Grid
end
