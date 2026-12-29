import WideGrid
/-!
# The translated grid preserves every large thermal weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


lemma Grid.three (h : Grid F p C r) (u : 0 < x) (v : 0 < y)
    (g : n*x ≤ spanAt r) (a : y ≤ spanAt r) (k : 0 < n) :
    ThreeNear (fun m => value F p (m*n,x,y)) C FiveBox.tiny := by
  have f (m : ℕ) (i : 0 < m) (j : m ≤ 3) :=
    h.cells (m*n) x y (Nat.mul_pos i k) u v
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul j g) a
  exact ⟨f 1 one_pos (by decide),f 2 two_pos (by decide),f 3 (by decide) le_rfl⟩

lemma Grid.start (h : Grid F p C r) (u : 0 < x) (v : 0 < y)
    (g : x ≤ spanAt r) (a : y ≤ spanAt r) :
    ThreeNear (fun m => value F p (m,x,y)) C FiveBox.tiny := by
  simpa only [Nat.mul_one] using h.three u v (by rwa [one_mul]) a one_pos

theorem stays (h : Grid F p C r) (w₀ : Padded (fun t => value F p (t,x,y)) w)
    (u : 0 < x) (v : 0 < y) (a : y ≤ spanAt r) (k : 0 < n)
    (g : n*x ≤ spanAt r) (q : 1/2 < w i) : 1/2 < w i ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m; simpa using q
    have t : m*x ≤ spanAt r := (Nat.mul_le_mul_right x (Nat.le_succ m)).trans g
    apply no_middle (i:=i) (resample w₀ k) (h.three u v g a k)
    rw [pow_succ]
    have b := ih (by omega) t
    exact (by norm_num : (1:ℝ)/4 ≤ 1/2 * (1/2)).trans
      (mul_le_mul b.le q.le (by norm_num) (by linarith only [b]))

theorem excluded (h : Grid F p C r) (w₀ : Padded (fun t => value F p (t,x,y)) w)
    (u : 0 < x) (v : 0 < y) (a : y ≤ spanAt r) (k : 0 < n) (g : n*x ≤ spanAt r)
    {I : Set ℕ} (b : portion I w n ≤ 1/2) :
    ∀ i ∈ I, w i ≤ 1/2 := by
  intro i z
  by_contra! q
  have e := ((w₀.2.2 n k).summable.indicator I).le_tsum i
    (fun j _ => Set.indicator_nonneg (f:=fun k => w k ^ n) (fun k _ => pow_nonneg (w₀.1 k) _) j)
  rw [Set.indicator_of_mem z] at e
  exact (stays h w₀ u v a k g q).not_ge (e.trans b)

#print axioms stays
#print axioms excluded

end YMCS.Marked.FiniteLevel.WindowTest
