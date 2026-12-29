import WideNormalize
/-!
# Uniform control through the two spatial spans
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


def Local (F : Logs) (p C ε : ℝ) (L : ℕ) :=
  ∀ t x y, 0 < t → 0 < x → 0 < y → t ≤ L → x ≤ L → y ≤ L →
    |value F p (t,x,y)-C| ≤ ε

structure Grid (F : Logs) (p C : ℝ) (r : ℕ) : Prop where
  floor : 1/2 ≤ C
  count : C ≤ (r:ℝ)+1/8
  cells : ∀ t x y, 0 < t → 0 < x → 0 < y → t*x ≤ 3*spanAt r → y ≤ spanAt r →
    |value F p (t,x,y)-C| ≤ FiveBox.tiny

lemma discard (hm : 0 < m) (t : ℕ) (p : 0 ≤ u) : u ≤ factor m t ^ 2 * u :=
  le_mul_of_one_le_left p (one_le_pow₀ (unit hm _))

theorem to_grid (h : Local (B.logs l j) p C ε (3*m)) (hm : 0 < m)
    (a : 1/2 ≤ C) (b : C ≤ (r:ℝ)+1/8)
    (q : price m (spanAt r) ^ 2 * ε ≤ FiveBox.tiny) :
    Grid (B.logs l j) p C r := by
  refine ⟨a,b,?_⟩
  intro t x y pt px py tx vy
  have nn : 0 ≤ ε := (abs_nonneg _).trans
    (h 1 1 1 one_pos one_pos one_pos (by omega) (by omega) (by omega))
  have charge : factor m t ^ 2 * (factor m y ^ 2 * (factor m x ^ 2 * ε)) ≤ FiveBox.tiny := by
    have f := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by
        have pos (i : ℕ) := zero_le_one.trans (unit hm i)
        exact mul_nonneg (mul_nonneg (pos _) (pos _)) (pos _)) (afford hm pt px tx vy) 2) nn
    exact le_trans (by ring_nf; exact le_rfl) (f.trans q)
  have d := (discard hm t (u:=factor m y ^ 2 * (factor m x ^ 2 * ε)) (by positivity)).trans charge
  have w := (discard hm y (u:=factor m x ^ 2 * ε) (by positivity)).trans d
  have c := B.rotation l j
  refine (axis (line p B l j x y) hm pt charge ?_).trans charge
  intro i pi hi
  rw [turn c pi px py]
  apply axis (line p B l j i x) hm py d
  intro k pk hk
  rw [turn c pk pi px]
  apply axis (line p B l j k i) hm px w
  exact fun u pu hu => h u k i pu pk pi hu hk hi

#print axioms to_grid

end YMCS.Marked.FiniteLevel.WindowTest
