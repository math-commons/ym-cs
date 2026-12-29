import BandPanel

/-!
# A single upper seed from a positive decomposition including the fermion states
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

def seedCost (d : ℕ) := cap/(4*d)

lemma log_lower (v : 0 ≤ δ) (h : δ ≤ 1/2) : -2*δ ≤ log (1-δ) := by
  have w : 0 < 1-δ := by linarith
  have b := log_le_sub_one_of_pos (inv_pos.mpr w)
  rw [log_inv] at b
  have k := mul_le_mul_of_nonneg_right b w.le
  rw [sub_mul,inv_mul_cancel₀ w.ne'] at k
  have x : -log (1-δ) ≤ 2*δ := by
    apply le_of_mul_le_mul_right _ w
    linarith only [k,mul_le_mul_of_nonneg_left h v]
  linarith only [x]

lemma seed_of_purity (u : 0 < d) (h : (1-seedCost d)^2 ≤ d*purity (box P R) 2 2) :
    mainCost (Stress.rect P) d R ≤ cap := by
  have o : (1:ℝ) ≤ d := by exact_mod_cast u
  have p : (0:ℝ) < d := by positivity
  have v : 0 ≤ seedCost d := by unfold seedCost cap; positivity
  have w : seedCost d ≤ 1/2 := by
    rw [seedCost,cap,div_le_iff₀ (by positivity)]
    linarith only [o]
  have m : 0 < 1 - seedCost d := by linarith only [w]
  have k := Real.log_le_log (pow_pos m 2) h
  rw [log_pow,purity,log_mul p.ne' (exp_pos _).ne',log_exp] at k
  rw [mainCost,cost,Stress.rect,Stress.rect]
  simp only [box,one_mul,Nat.cast_ofNat] at k
  have b := mul_le_mul_of_nonneg_right k p.le
  have f := mul_le_mul_of_nonneg_right (log_lower v w) p.le
  have y : seedCost d * (d:ℝ) = cap/4 := by unfold seedCost; field_simp
  linarith only [b,f,y]

theorem seed_from_panel (a : Candidate 1 l P) (r : Profile β w 1 l P)
    (j : ∀ i, 0 < β i) (e : Tendsto β atTop (𝓝[>] 0)) (c : 0 < R) (u : 0 < d)
    (v : BandShape β w 1 l R 1 2 2 d (seedCost d)) :
    mainCost (Stress.rect P) d R ≤ cap := by
  have o : (1:ℝ) ≤ d := by exact_mod_cast u
  refine seed_of_purity u (band_purity r j e c (unpriced one_pos a c) v ?_)
  rw [seedCost,cap,div_le_iff₀ (by positivity)]
  linarith only [o]

#print axioms log_lower
#print axioms seed_of_purity
#print axioms seed_from_panel

end YMCS.Five.Exterior.Slab.Band
