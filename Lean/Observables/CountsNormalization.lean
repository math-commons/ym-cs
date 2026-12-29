import CountsExtend

/-!
# Control the unknown normalization on both ends of the extrapolation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}
variable (V : Cuts)

def fee (r : ℕ) := growth r (degree r) * degree r^(r+1)

lemma growth_one (r : ℕ) : 1 ≤ growth r (degree r) := by
  have d := degree_one r
  have p := one_le_pow₀ d (n:=r+1)
  have q := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=3*size r)
  have l := one_le_pow₀ (show 1 ≤ 2*degree r+2 by linarith) (n:=r)
  unfold growth
  exact (one_le_mul_of_one_le_of_one_le q (p.trans (le_add_of_nonneg_right (zero_le_one.trans l)))).trans
    (le_add_of_nonneg_right (zero_le_one.trans l))

lemma fee_one (r : ℕ) : 1 ≤ fee r :=
  one_le_mul_of_one_le_of_one_le (growth_one r) (one_le_pow₀ (degree_one r))

lemma first (p : 2 ≤ t) (s : ℕ) :
    val V t s 1 = pay V t s * mass (weights (V.W s) t) := by
  rw [normalize V s p one_pos,pow_one]
  simp [moments,mass]

lemma lower (p : 2 ≤ t) (l : t ≤ s) : 1 ≤ val V t s 1 := by
  have b := le_hasSum (series V t 1 (p.trans l)) 0
    (fun i _ => pow_nonneg (node_range V p one_pos i).1 _)
  have v : node V t 1 0 = 1 := by rw [node,pow_one,one_mul]; exact div_self (pos V t).ne'
  simpa only [v,one_pow] using b

lemma coeff (p : 2 ≤ t) (s j : ℕ) :
    coefficient (val V t s) j = pay V t s ^ j * u (weights (V.W s) t) j := by
  rw [u,← scale_input]
  exact coefficient_agree _ fun i a _ => normalize V s p a

lemma seed (p : 2 ≤ t) (l : t ≤ s) (a : u (weights (V.D t) t) (r+1) ≤ 1)
    (h : u (weights (V.W s) t) (r+1) ≤ ε) :
    |coefficient (val V t s) (r+1)| ≤ degree r^(r+1)*ε := by
  have d := valid (V.row s) p
  have b := crossed V p one_pos l
  rw [one_mul,first V p] at b
  have k := (mass_le (valid (V.col t) p) (Nat.succ_pos r) a)
  rw [← degree_cast] at k
  have q := (le_mul_of_one_le_right (pay_pos V t s).le (mass_one d)).trans (b.trans k)
  rw [coeff V p,abs_of_nonneg (mul_nonneg (pow_nonneg (pay_pos V t s).le _) (u_nn d _))]
  exact mul_le_mul (pow_le_pow_left₀ (pay_pos V t s).le q _) h (u_nn d _)
    (pow_nonneg (zero_le_one.trans (degree_one r)) _)

#print axioms growth_one
#print axioms fee_one
#print axioms first
#print axioms lower
#print axioms coeff
#print axioms seed

end YMCS.Five.Exterior.Counts
