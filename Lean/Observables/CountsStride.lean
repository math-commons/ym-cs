import CountsNodes

/-!
# Every new length lies on a short progression starting inside the measured interval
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

def size (r : ℕ) := (r+1) + terms r r

lemma size_hi (r : ℕ) : r+1 ≤ size r := Nat.le_add_right ..

lemma size_pos (r : ℕ) : 0 < size r := (Nat.succ_pos _).trans_le (size_hi r)

lemma land (i : 0 < t) (a : 2*K*t < s) (b : s ≤ 4*K*t) :
    ∃ x n : ℕ, K*t ≤ x ∧ n ≤ 3*K ∧ s = x+t*n ∧ ∀ j < K, x+t*j ≤ 2*K*t := by
  have h : 2*K ≤ s/t := (Nat.le_div_iff_mul_le i).mpr a.le
  have y : s/t ≤ 4*K := (Nat.div_le_div_right b).trans_eq (Nat.mul_div_cancel _ i)
  have m := Nat.mod_lt s i
  refine ⟨K*t + s%t,s/t-K,Nat.le_add_right ..,by omega,?_,?_⟩
  · rw [Nat.mul_sub_left_distrib,mul_comm K t]
    have p := Nat.mul_le_mul_left t (by omega : K ≤ s/t)
    have e := Nat.mod_add_div s t
    omega
  intro j u
  have w := Nat.mul_le_mul_left t u
  rw [show 2*K*t = K*t+t*K by ring]
  rw [Nat.mul_succ] at w
  omega

lemma along (i : 0 < t) (k : 0 < K) (g : terms r r ≤ K)
    (a : 2*K*t < s) (b : s ≤ 4*K*t) (v : 0 ≤ ε) (f : ℕ → ℝ)
    (e : ∀ x, 0 < x → expansion (terms r r) (fun j => f (x+t*j)))
    (u : ∀ x, K*t ≤ x → x ≤ 2*K*t → |f x| ≤ ε) :
    |f s| ≤ 3^(3*K)*ε := by
  obtain ⟨x,n,h,q,d,y⟩ := land i a b
  have p := (e x ((Nat.mul_pos k i).trans_le h)).bound v
    (fun j l => u _ (h.trans (Nat.le_add_right ..)) (y j (l.trans_le g))) n
  rw [d]
  exact p.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) q) v)

#print axioms size_hi
#print axioms size_pos
#print axioms land
#print axioms along

end YMCS.Five.Exterior.Counts
