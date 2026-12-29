import BandChain

/-!
# Control the eight dyadic corner logs from the one-sided tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}

structure Edges (F : Box) (d : ℕ) (t e : ℝ) : Prop where
  a : |cost F d t t t| ≤ e
  b : |cost F d t t (2*t)| ≤ e
  c : |mainCost F d t| ≤ e

lemma small_edge (a : Trace F) (p : 0 < d) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (m : cost F d t x y ≤ 13*e) (w : e ≤ cap) (z : 0 ≤ e)
    (l : -e ≤ cost F d (2*(2*t)) x y) : |cost F d (2*t) x y| ≤ e := by
  have g : 0 < 2*t := by positivity
  unfold cap at w
  refine abs_le.mpr ⟨l.trans (count_anti a g i j (by linarith) _),?_⟩
  exact (count_cool a p h i j m (by linarith only [w])).trans
    (by linarith only [mul_le_mul_of_nonneg_left w z,z])

lemma Chain.edges (a : Trace F) (u : Chain F d R b₀) (w : e ≤ cap)
    (b : bound F d R b₀ n ≤ e) (c : b₀ (n+1) ≤ e) (l : b₀ (n+2) ≤ e) :
    Edges F d (side R (n+1)) e := by
  have z := (u.nn_bound n).trans b
  have h := side_pos u.pos n
  have m := (le_max_left _ _).trans b
  have r := (le_max_right _ _).trans b
  have v := step_wide a u.rank h (u.guard n) m r w z
  have i := (u.guard (n+1)).square
  have j := (u.guard (n+1)).first
  have k := (u.guard (n+2)).square
  rw [side_succ] at i j
  rw [show n+2 = n+1+1 by omega,side_succ,side_succ] at k
  rw [side_succ]
  have f : 0 < 2*side R n := by positivity
  have g : 0 < 2*(2*side R n) := by positivity
  exact ⟨small_edge a u.rank h f f (m.trans (by linarith only [z])) w z ((neg_le_neg c).trans i),
    small_edge a u.rank h f g (v.1.trans (by linarith only [z])) w z ((neg_le_neg c).trans j),
    small_edge a u.rank h g g v.2 w z ((neg_le_neg l).trans (k.trans (count_anti a g g g (by linarith) d)))⟩

theorem Chain.eventual_edges (a : Trace F) (u : Chain F d R b₀)
    (p : 0 < e) (w : e ≤ cap) : ∀ᶠ n in atTop, Edges F d (side R n) e := by
  obtain ⟨N,v⟩ := eventually_atTop.mp (u.shrink a p)
  filter_upwards [eventually_ge_atTop (N+1)] with n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact u.edges a w (v _ (by omega)) ((le_max_right _ _).trans (v _ (by omega)))
    ((le_max_right _ _).trans (v _ (by omega)))

#print axioms small_edge
#print axioms Chain.edges
#print axioms Chain.eventual_edges

end YMCS.Five.Exterior.Slab.Band
