import LatticeWide

/-!
# A spatially uniform bound on every nonleading transfer weight at fixed lattice spacing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {U V W z : ℝ}

lemma Ready.tail (h : Ready β k t) (a : t ≤ x) (b : t ≤ y)
    (c : x ≤ 2*(2^i*t)) (d : y ≤ 2*(2^i*t)) :
    exp (error β k (2^i*t) x y) - 1 ≤ exp (-(2:ℝ)^i) := by
  have z := h.rectangle a b le_rfl c d
  have l := allowance_pos i
  have o : budget 2 i ≤ 1/2 := by unfold budget; linarith [fourth i]
  have e := exp_estimate z.1 (z.2.trans o)
  have v := z.2
  unfold budget allowance at v
  linarith [exp_pos (-(2:ℝ)^i)]

theorem Ready.gap (h : Ready β k t) (a : t ≤ x) (b : t ≤ y) (j : ℕ) :
    unitWeight (bareList k β x y) (j+1) ≤ exp (-1/(t:ℝ)) := by
  let i := max x y
  have p := h.2.1
  have u := Nat.lt_two_pow_self (n:=i)
  have v := Nat.le_mul_of_pos_right (2^i) (show 0 < t by omega)
  have e := h.tail (i:=i) a b (by unfold i at *; omega) (by unfold i at *; omega)
  have q := bare_valid k x y h.1
  have r := residual_sum q (p.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i)))
  have s := (r.summable.le_tsum j (fun d _ => pow_nonneg (div_nonneg (q.1 _) q.top.le) _)).trans_eq r.tsum_eq
  have g : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have f : (exp (-1/(t:ℝ)))^(2^i*t) = exp (-(2:ℝ)^i) := by
    rw [← exp_nat_mul]
    push_cast
    congr 1
    field_simp
  by_contra! no
  exact (pow_lt_pow_left₀ no (exp_pos _).le
    (show 2^i*t ≠ 0 by positivity)).not_ge ((s.trans e).trans_eq f.symm)

#print axioms Ready.tail
#print axioms Ready.gap

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
