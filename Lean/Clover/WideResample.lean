import WideLine
/-!
# Continue moments from a window of three blocks
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox Torus.ShortTrace
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


theorem extend (h : Padded Z w) (hm : 0 < m) (q : 3 ≤ n)
    (lo : n*m ≤ x) (hi : x ≤ (n+1)*m)
    (v : 4*((n:ℝ)+1)^2*ε ≤ 1)
    (e : ∀ i : ℕ, 0 < i → i ≤ 3*m → |Z i-C| ≤ ε) :
    |Z x-C| ≤ 24*((n:ℝ)+1)^2*ε := by
  have three : ThreeNear (fun i => Z (i*m)) C ε :=
    ⟨e _ (by positivity) (by omega),e _ (by positivity) (by omega),e _ (by positivity) le_rfl⟩
  have nn : 0 ≤ ε := (abs_nonneg _).trans three.1
  have mid (j : ℕ) (p : 0 < j) (b : j ≤ n+1) :
      |Z (j*m)-C| ≤ 8*((n:ℝ)+1)^2*ε := by
    have u : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast b
    refine (line_control (resample h hm) three p (le_trans ?_ v)).trans ?_ <;> gcongr
  have z := mid (n-1) (by omega) (by omega)
  have u := mid (n+1) (by omega) le_rfl
  have f : m < n*m := by simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < n) hm
  rw [Nat.sub_mul,one_mul] at z
  rw [Nat.succ_mul] at u hi
  have w := fill h f lo hi (by linarith only [(abs_le.mp z).2])
    (mid n (by omega) (by omega)) (by linarith only [(abs_le.mp u).2])
  linarith only [w]

#print axioms extend

end YMCS.Marked.FiniteLevel.WindowTest
