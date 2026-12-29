import LatticeCorners

/-!
# Uniform thermal estimates on the full dyadic sequence at fixed mesh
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

def allowance (i : ℕ) := exp (-(2:ℝ)^i)/82944

lemma allowance_pos (i : ℕ) : 0 < allowance i := by unfold allowance; positivity

lemma allowance_small (i : ℕ) : allowance i ≤ 1/288 := by
  have a := exp_le_one_iff.mpr (show -(2:ℝ)^i ≤ 0 by exact neg_nonpos.mpr (by positivity))
  unfold allowance
  linarith

lemma allowance_step (i : ℕ) : allowance (i+1) = 82944*(allowance i)^2 := by
  rw [allowance,allowance,pow_succ,show -((2:ℝ)^i*2) = -2^i + -2^i by ring,exp_add]
  ring

theorem Corners.iterate (h : Corners β k t (allowance 0)) (p : 0 ≤ β) (q : 2 ≤ t) (n : ℕ) :
    Corners β k (2^n*t) (allowance n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,allowance_step]
    exact ih.step p (q.trans (Nat.le_mul_of_pos_left t (by positivity))) (allowance_small _)

def Ready (β : ℝ) (k : ℤ) (t : ℕ) :=
  0 ≤ β ∧ 2 ≤ t ∧ Corners β k t (allowance 0)

def budget (K : ℝ) (i : ℕ) := 9*K^2*allowance i

theorem Ready.cover (h : Ready β k t) (g : 0 ≤ K) (a : 2^i*t ≤ x) (b : 2^i*t ≤ y)
    (v : 2^i*t ≤ n) (c : (x:ℝ) ≤ K*↑(2^i*t)) (d : (y:ℝ) ≤ K*↑(2^i*t)) :
    0 ≤ error β k n x y ∧ error β k n x y ≤ budget K i := by
  have u := h.2.1.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i))
  exact ⟨error_nn h.1 (u.trans v) k x y,(error_anti h.1 u v k x y).trans
    ((h.2.2.iterate h.1 h.2.1 i).cover h.1 u g a b c d)⟩

lemma allowance_decay : Tendsto allowance atTop (𝓝 0) := by
  have y := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).div_const 82944
  rwa [zero_div] at y

lemma budget_decay (K : ℝ) : Tendsto (budget K) atTop (𝓝 0) := by
  have y := allowance_decay.const_mul (9*K^2)
  rwa [mul_zero] at y

#print axioms allowance_pos
#print axioms allowance_small
#print axioms allowance_step
#print axioms Corners.iterate
#print axioms Ready.cover
#print axioms allowance_decay
#print axioms budget_decay

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
