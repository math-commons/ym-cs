import SeedLines
import FiveThreshold
/-!
# Effective multiplicity at a lattice point
Normalize a padded list using the ratio of its first two power sums.
A small third-moment defect forces the log multiplicity close to log d.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh
open Torus.ShortTrace
variable {f X : ℕ → ℝ} {ε : ℝ}

def headLog (f : ℕ → ℝ) := 2*f 1 - f 2
def bend (f : ℕ → ℝ) := f 1 + f 3 - 2*f 2
def Samples (f : ℕ → ℝ) := ∃ X, Padded (fun t => exp (f t)) X

lemma Samples.normal (h : Samples f) :
    ∃ z, Five.Moments z (exp (headLog f)) (bend f) := by
  obtain ⟨w,p⟩ := h
  let D := exp (f 1-f 2)
  have u (j : ℕ) (a : 0 < j) :
      HasSum (fun i => (w i * D)^j) (exp (f j + j*(f 1-f 2))) := by
    simp only [mul_pow,exp_add,exp_nat_mul]
    exact (p.2.2 j a).mul_right (D^j)
  refine ⟨fun i => w i * D, exp_pos _,fun i => mul_nonneg (p.1 i) (exp_pos _).le,
    fun _ _ a => mul_le_mul_of_nonneg_right (p.2.1 a) (exp_pos _).le,?_,?_,?_⟩
  · have a := u 1 (by decide)
    norm_num only [pow_one,Nat.cast_one,one_mul] at a
    rwa [show f 1 + (f 1 - f 2) = headLog f by unfold headLog; ring] at a
  · have a := u 2 (by decide)
    norm_num only [Nat.cast_ofNat] at a
    rwa [show f 2 + 2*(f 1 - f 2) = headLog f by unfold headLog; ring] at a
  have a := u 3 (by decide)
  norm_num only [Nat.cast_ofNat] at a
  rw [← exp_add,show headLog f + bend f = f 3 + 3*(f 1-f 2) by unfold headLog bend; ring]
  exact a

lemma Samples.nonneg (h : Samples f) : 0 ≤ headLog f ∧ 0 ≤ bend f := by
  obtain ⟨_,u⟩ := h.normal
  have v := u.defect
  have r : 0 ≤ exp (headLog f) * (exp (bend f) - 1) := by
    rw [← v.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (u.nn i) (sq_nonneg _)
  exact ⟨one_le_exp_iff.mp u.one_le,
    one_le_exp_iff.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right r u.positive))⟩

theorem Samples.round (h : Samples f) (v : bend f ≤ 3*ε) (s : ε ≤ 1/128) :
    ∃ d : ℕ, 0 < d ∧ |headLog f - log d| ≤ 48*ε := by
  obtain ⟨_,u⟩ := h.normal
  obtain ⟨d,_,r⟩ := u.count
  have q := Five.exp_estimate h.nonneg.2 (by linarith only [v,s])
  have m : |(d:ℝ) - exp (headLog f)| ≤ (24*ε) * exp (headLog f) := by
    refine r.trans ?_
    rw [mul_comm (exp (headLog f)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [q,v]) u.positive.le
  have t : 24*ε ≤ 1/2 := by linarith only [s]
  have a : 0 < (d:ℝ) := by
    linarith only [(abs_le.mp m).1,u.positive,mul_le_mul_of_nonneg_right t u.positive.le]
  have g := Five.log_ratio a u.positive m t
  rw [log_exp] at g
  exact ⟨d,Nat.cast_pos.mp a,by linarith only [g]⟩

end ConvexMesh

#print axioms ConvexMesh.Samples.normal
#print axioms ConvexMesh.Samples.nonneg
#print axioms ConvexMesh.Samples.round

end FiveBox
end YMCS.Marked.FiniteLevel
