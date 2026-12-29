import CountsNormalization

/-!
# Widen one lattice side at fixed cutoff with an exact rank ceiling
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

lemma restore (p : 2 ≤ t) (l : t ≤ s) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (q : |coefficient (val V t s) (r+1)| ≤ growth r (degree r) * ε) :
    u (weights (V.W s) t) (r+1) ≤ fee r*ε := by
  have d := one_pos.trans_le (degree_one r)
  have w := valid (V.row s) p
  have v := pay_pos V t s
  refine (unscale w (Nat.succ_pos r) (mul_nonneg
    (zero_le_one.trans (fee_one r)) he) e ?_).2
  apply le_of_mul_le_mul_left _ (pow_pos v (r+1))
  rw [← coeff V p,← degree_cast]
  refine ((le_abs_self _).trans q).trans ?_
  have b := lower V p l
  rw [first V p] at b
  refine (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (growth_one r)) he)
    (one_le_pow₀ b (n:=r+1))).trans ?_
  unfold fee
  rw [div_pow,mul_pow]
  field_simp
  exact le_of_eq (by ring)

lemma step (p : 2 ≤ t) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m, 0 < m → m ≤ r+1 → u (weights (V.D (m*t)) t) (r+1) ≤ ε)
    (b : ∀ x, t ≤ x → x ≤ 2*size r*t → u (weights (V.W x) t) (r+1) ≤ ε)
    (l : t ≤ s) (h : s ≤ 4*size r*t) :
    u (weights (V.W s) t) (r+1) ≤ fee r*ε := by
  have k := le_mul_of_one_le_left he (fee_one r)
  have q := k.trans e.le
  rcases le_or_gt s (2*size r*t) with z|z
  · exact (b s l z).trans k
  have y := a 1 one_pos (by omega)
  rw [one_mul] at y
  have v : t ≤ size r*t := Nat.le_mul_of_pos_left _ (size_pos _)
  exact restore V p l he e
    (extend (by omega : 0 < t) (one_pos.trans_le (degree_one r)) he
      (val V t) (nodes V t r) (nodes_ok V p r)
      (fun _ u _ m j => truncate V p m ((Nat.mul_le_mul_right t (size_hi r)).trans u) q (a _ m j))
      (fun _ u w => seed V p (v.trans u) (y.trans q) (b _ (v.trans u) w)) z h)

#print axioms restore
#print axioms step

end YMCS.Five.Exterior.Counts
