import SeedTail
/-!
# The heavy modes persist under all allowed integer time multiples
A first descent through one half would put a power in [1/4,1/2].
Three ordinary moments exclude that interval. No multiplicity matching is used.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Torus.ShortTrace
variable {r x y n i : ℕ} {F : Logs} {w : ℕ → ℝ}

lemma resample {Z : ℕ → ℝ} (a : Padded Z w) (p : 0 < n) :
    Padded (fun m => Z (m*n)) (fun j => w j ^ n) := by
  refine ⟨fun j => pow_nonneg (a.1 _) _,fun i j b =>
    pow_le_pow_left₀ (a.1 _) (a.2.1 b) _,?_⟩
  intro m h
  simp only [← pow_mul,Nat.mul_comm n m]
  exact a.2.2 _ (Nat.mul_pos h p)

lemma thrice (a : GridNear F r) (u : 0 < x) (v : 0 < y)
    (p : 0 < n) (g : n*x*y ≤ spanAt r^2) :
    ThreeNear (fun m => primed F (m*n,x,y)) (exp (offset F)) tiny := by
  have f (m : ℕ) (h : 0 < m) (k : m ≤ 3) : Region r (m*n) x y :=
    ⟨Nat.mul_pos h p,u,v,by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      rw [Nat.mul_assoc] at g
      exact Nat.mul_le_mul k g⟩
  exact ⟨a _ _ _ (f 1 one_pos (by decide)),a _ _ _ (f 2 two_pos (by decide)),
    a _ _ _ (f 3 (by decide) le_rfl)⟩

lemma no_middle {Z : ℕ → ℝ} {c : ℝ} (h : Padded Z w) (a : ThreeNear Z c tiny)
    (k : 1/4 ≤ w i) : 1/2 < w i := by
  by_contra! b
  obtain ⟨v,u⟩ := small_defect h a
  have z := (le_hasSum v i fun j _ => mul_nonneg (h.1 j) (sq_nonneg _)).trans u
  have y := light_term (h.1 i) b
  unfold tiny at z
  linarith only [z,y,k]

theorem heavy_stays (h : Padded (fun t => primed F (t,x,y)) w) (a : GridNear F r)
    (u : 0 < x) (v : 0 < y) (p : 0 < n) (g : n*x*y ≤ spanAt r^2)
    (q : 1/2 < w i) : 1/2 < w i ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m; simpa using q
    have t : m*x*y ≤ spanAt r^2 :=
      (Nat.mul_le_mul_right y (Nat.mul_le_mul_right x (Nat.le_succ m))).trans g
    apply no_middle (i:=i) (resample h p) (thrice a u v p g)
    rw [pow_succ]
    have b := ih (by omega) t
    exact (by norm_num : (1:ℝ)/4 ≤ 1/2 * (1/2)).trans
      (mul_le_mul b.le q.le (by norm_num) (by linarith only [b]))

def portion (I : Set ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑' i, I.indicator (fun j => w j ^ n) i

theorem heavy_excluded (h : Padded (fun t => primed F (t,x,y)) w) (a : GridNear F r)
    (u : 0 < x) (v : 0 < y) (p : 0 < n) (g : n*x*y ≤ spanAt r^2)
    {I : Set ℕ} (b : portion I w n ≤ 1/2) :
    ∀ i ∈ I, w i ≤ 1/2 := by
  intro i z
  by_contra! q
  have e := ((h.2.2 n p).summable.indicator I).le_tsum i
    (fun j _ => Set.indicator_nonneg (f:=fun k => w k ^ n) (fun k _ => pow_nonneg (h.1 k) _) j)
  rw [Set.indicator_of_mem z] at e
  exact (heavy_stays h a u v p g q).not_ge (e.trans b)

lemma portion_power {Z : ℕ → ℝ} (h : Padded Z w) (I : Set ℕ) (p : 0 < n) :
    portion I w n ≤ (∑' i, I.indicator w i)^n := by
  have d (i : ℕ) :
      I.indicator (fun j => w j ^ n) i = (I.indicator w i)^n := by
    by_cases e : i ∈ I
    · rw [Set.indicator_of_mem e,Set.indicator_of_mem e]
    rw [Set.indicator_of_notMem e,Set.indicator_of_notMem e,zero_pow p.ne']
  unfold portion
  simp_rw [d]
  exact sum_power ((Stress.padded_linear h).summable.indicator I)
    (Set.indicator_nonneg (fun j _ => h.1 j)) p

#print axioms resample
#print axioms thrice
#print axioms no_middle
#print axioms heavy_stays
#print axioms heavy_excluded
#print axioms portion_power

end FiveBox
end YMCS.Marked.FiniteLevel
