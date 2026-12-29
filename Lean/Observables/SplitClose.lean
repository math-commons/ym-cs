import BandRapid

/-!
# Uniform smallness of the effective count from an adjusted thermal trace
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
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u J : ℝ}

lemma close_log (p : 0 < d) (h : |exp x - d| ≤ e) (s : e ≤ (d:ℝ)/2) :
    |(x-log d)*d| ≤ 2*e := by
  have j : (0:ℝ) < d := by exact_mod_cast p
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (x-log d)) j.le
  rw [exp_sub,exp_log j,div_mul_cancel₀ _ j.ne'] at a
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (log d-x)) (exp_pos x).le
  rw [exp_sub,exp_log j,div_mul_cancel₀ _ (exp_pos _).ne'] at b
  have r := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  refine ⟨?_,by linarith only [a,h.2,r]⟩
  rcases le_total (log d) x with u|u
  · exact (by linarith only [r] : -(2*e) ≤ 0).trans
      (mul_nonneg (sub_nonneg.mpr u) j.le)
  have g := mul_le_mul_of_nonneg_left (show (d:ℝ)/2 ≤ exp x by linarith only [s,h.1])
    (sub_nonneg.mpr u)
  linarith only [g,b,h.1]

lemma close_count (p : 0 < d) (s : e ≤ d/2) (h : CloseAt F z d e t x y)
    (b : CloseAt F z d e (2*t) x y) : |cost F d t x y| ≤ 6*e := by
  unfold CloseAt LimitRank.Z at h b
  have v := abs_le.mp (close_log p h s)
  have w := abs_le.mp (close_log p b s)
  unfold LimitRank.excess at v w
  unfold cost
  rw [abs_le]
  constructor <;> linarith only [v,w]

lemma pref_ge (d : ℕ) : 1 ≤ pref d := by
  have i : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (degree_one d)) i

#print axioms close_log
#print axioms close_count
#print axioms pref_ge

end YMCS.Five.Exterior.Slab.Band
