import LatticeJoint

/-!
# Thermal control above a fixed minimum spatial size, without aspect assumptions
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

def Wide (β : ℝ) (k : ℤ) (t u : ℕ) (ε : ℝ) :=
  ∀ x y, t ≤ x → t ≤ y → x ≤ 2*u → y ≤ 2*u → error β k u x y ≤ ε

lemma fourth (i : ℕ) : 432 * allowance i ≤ 1/2 := by
  have v := exp_le_one_iff.mpr (show -(2:ℝ)^i ≤ 0 by exact neg_nonpos.mpr (by positivity))
  unfold allowance
  linarith

lemma Ready.widen (h : Ready β k t) (g : Wide β k t (2^i*t) (budget 2 i))
    (a : t ≤ x) (b : t ≤ y) (c : x ≤ 4*(2^i*t)) (d : y ≤ 4*(2^i*t)) :
    error β k (2^i*t) x y ≤ 432*allowance i := by
  have u := Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i)
  have p := h.2.1.trans u
  have l := allowance_pos i
  have r : 0 ≤ budget 2 i := by unfold budget; positivity
  have j : (x:ℝ) ≤ 4*↑(2^i*t) := by exact_mod_cast c
  have o : (y:ℝ) ≤ 4*↑(2^i*t) := by exact_mod_cast d
  by_cases v : 2^i*t ≤ x
  · by_cases w : 2^i*t ≤ y
    · have e := (h.cover (by norm_num) v w le_rfl j o).2
      unfold budget at e
      linarith
    exact (along p r j (g _ _ u b (by omega) (by omega))
      (g _ _ b (by omega) (by omega) le_rfl) (cross_x h.1 p v k y)).trans_eq
        (by unfold budget; ring)
  by_cases w : 2^i*t ≤ y
  · exact (along p r o (g _ _ a u (by omega) (by omega))
      (g _ _ (by omega) a le_rfl (by omega)) (cross_y h.1 p w k x)).trans_eq
        (by unfold budget; ring)
  exact (g _ _ a b (by omega) (by omega)).trans (by unfold budget; linarith)

theorem Ready.wide (h : Ready β k t) (i : ℕ) : Wide β k t (2^i*t) (budget 2 i) := by
  induction i with
  | zero =>
    intro x y a b c d
    simp only [pow_zero,one_mul] at c d ⊢
    exact (h.2.2.cover h.1 h.2.1 (by norm_num : (0:ℝ) ≤ 2) a b
      (by exact_mod_cast c) (by exact_mod_cast d))
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    intro x y a b c d
    have p := h.2.1.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i))
    have e := h.widen ih a b (by omega) (by omega)
    have q : error β k (2*(2^i*t)) x y ≤ 4*(error β k (2^i*t) x y)^2 :=
      cooled (bare_valid k _ _ h.1) p (e.trans (fourth i))
    rw [budget,allowance_step]
    nlinarith only [q,pow_le_pow_left₀ (error_nn h.1 p k x y) e 2,sq_nonneg (allowance i)]

theorem Ready.rectangle (h : Ready β k t) (a : t ≤ x) (b : t ≤ y) (v : 2^i*t ≤ n)
    (c : x ≤ 2*(2^i*t)) (d : y ≤ 2*(2^i*t)) :
    0 ≤ error β k n x y ∧ error β k n x y ≤ budget 2 i := by
  have p := h.2.1.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i))
  exact ⟨error_nn h.1 (p.trans v) k x y,(error_anti h.1 p v k x y).trans
    (h.wide i x y a b c d)⟩

#print axioms fourth
#print axioms Ready.widen
#print axioms Ready.wide
#print axioms Ready.rectangle

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
