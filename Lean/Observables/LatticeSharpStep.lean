import LatticeTimeFirst

/-!
# Propagation of a specified exponential rate to arbitrary spatial rectangles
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
variable {δ σ ρ z₀ : ℝ}

lemma Wide.expand (h : Wide β k t u ε) (p : 0 ≤ β) (q : 2 ≤ t) (r : t ≤ u)
    (a : t ≤ x) (b : t ≤ y) (c : x ≤ 4*u) (d : y ≤ 4*u) :
    error β k u x y ≤ 144*ε := by
  have g : Corners β k u ε := by
    intro x i y j
    exact h x y (by omega) (by omega) (by omega) (by omega)
  have z := q.trans r
  have l := g.nn p z
  have j : (x:ℝ) ≤ 4*u := by exact_mod_cast c
  have o : (y:ℝ) ≤ 4*u := by exact_mod_cast d
  by_cases v : u ≤ x
  · by_cases w : u ≤ y
    · exact (g.cover p z (by norm_num) v w j o).trans_eq (by ring)
    exact (along z l j (h _ _ r b (by omega) (by omega))
      (h _ _ b (by omega) (by omega) le_rfl) (cross_x p z v k y)).trans (by linarith)
  by_cases w : u ≤ y
  · exact (along z l o (h _ _ a r (by omega) (by omega))
      (h _ _ (by omega) a le_rfl (by omega)) (cross_y p z w k x)).trans (by linarith)
  exact (h _ _ a b (by omega) (by omega)).trans (by linarith)

def boundAt (z : ℝ) := exp (-z)/82944

lemma bound_small (g : 0 < z) : boundAt z ≤ 1/82944 := by
  unfold boundAt
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) (by norm_num)

lemma Wide.next (h : Wide β k t u (boundAt z)) (p : 0 ≤ β) (q : 2 ≤ t)
    (r : t ≤ u) (g : 0 < z) : Wide β k t (2*u) (boundAt (2*z)) := by
  intro x y a b c d
  have v := h.expand p q r a b (by omega) (by omega)
  have e : error β k u x y ≤ 1/2 := by linarith [bound_small g]
  have f : error β k (2*u) x y ≤ 4*(error β k u x y)^2 :=
    cooled (bare_valid k _ _ p) (q.trans r) e
  refine (f.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (error_nn p (q.trans r) k x y) v 2) (by norm_num))).trans_eq ?_
  rw [boundAt,boundAt,show -(2*z) = -z + -z by ring,exp_add]
  ring

theorem Wide.iterate (h : Wide β k t t (boundAt z)) (p : 0 ≤ β) (q : 2 ≤ t)
    (g : 0 < z) (n : ℕ) : Wide β k t (2^n*t) (boundAt (2^n*z)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact ih.next p q (Nat.le_mul_of_pos_left _ (by positivity)) (by positivity)

#print axioms Wide.expand
#print axioms bound_small
#print axioms Wide.next
#print axioms Wide.iterate

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
