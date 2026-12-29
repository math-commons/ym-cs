import BandTwoBare

/-!
# A missed population budget of one over 32d plus one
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
variable {u : ℝ}

def allowance (d : ℕ) := 1 / (32*(d:ℝ)+1)

lemma seed_margin (p : 0 < d) : allowance d < 1 := by
  rw [allowance,div_lt_iff₀ (by positivity)]
  have k : (0:ℝ) < d := by exact_mod_cast p
  linarith only [k]

lemma seed_budget (p : 0 < d) :
    -(1/16) ≤ 2*log (1-allowance d) * d := by
  have h : (0:ℝ) < d := by exact_mod_cast p
  have q := sub_pos.mpr (seed_margin p)
  have b := log_le_sub_one_of_pos (inv_pos.mpr q)
  rw [log_inv] at b
  have j : (1-allowance d)⁻¹-1 = 1/(32*(d:ℝ)) := by
    unfold allowance
    field_simp
    ring
  rw [j] at b
  have y := mul_le_mul_of_nonneg_right b h.le
  rw [show 1/(32*(d:ℝ))*d = 1/32 by field_simp] at y
  linarith only [y]

theorem seed_two (a : Candidate 1 l P) (r : Profile β w 1 l P)
    (j : ∀ i, 0 < β i) (e : Tendsto β atTop (𝓝[>] 0)) (c : 0 < R) (u : 0 < d)
    (v : BandShape β w 1 l R 1 2 2 d (allowance d)) :
    mainCost (Stress.rect P) d R ≤ 1/16 := by
  have p : (0:ℝ) < d := by exact_mod_cast u
  have h := band_purity r j e c (unpriced one_pos a c) v (seed_margin u).le
  have k := Real.log_le_log (pow_pos (sub_pos.mpr (seed_margin u)) 2) h
  rw [log_pow,purity,log_mul p.ne' (exp_pos _).ne',log_exp] at k
  rw [mainCost,cost,Stress.rect,Stress.rect]
  simp only [box,one_mul,Nat.cast_ofNat] at k
  linarith only [mul_le_mul_of_nonneg_right k p.le,seed_budget u]

#print axioms seed_margin
#print axioms seed_budget
#print axioms seed_two

end YMCS.Five.Exterior.Slab.Band
