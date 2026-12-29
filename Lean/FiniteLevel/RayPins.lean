import MeshChord
import MeshRound
/-!
# Integer constancy along a fine affine interpolation
Uniform steps smaller than a fraction of one multiplicity forbid a jump.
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
variable {x y p q M ε : ℝ} {L i : ℕ}

lemma exp_lip (a : exp x ≤ M) (b : exp y ≤ M) :
    |exp x - exp y| ≤ |x-y| * M := by
  have upper {x y : ℝ} (u : exp x ≤ M) : exp x - exp y ≤ |x-y| * M := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add,add_sub_cancel] at h
    refine le_trans (b := (x-y) * exp x) (by linarith only [h]) ?_
    exact mul_le_mul (le_abs_self _) u (exp_pos _).le (abs_nonneg _)
  have v := upper (y:=x) b
  rw [abs_sub_comm y x] at v
  exact abs_le.mpr ⟨by linarith only [v],upper a⟩

lemma ray_le (a : p ≤ M) (b : q ≤ M) (u : 0 < L) (e : i ≤ L) :
    ray p q L i ≤ M := by
  have h : Mid (ray p q L) := by
    intro j k l y
    have w : (k:ℝ)+k = j+l := by exact_mod_cast y
    unfold ray
    linarith only [congrArg (fun x => x*((q-p)/L)) w]
  exact h.ceiling (by rwa [ray_left]) (by rwa [ray_right _ _ u]) e

lemma ray_exp (a : exp p ≤ M) (b : exp q ≤ M) (u : 0 < L) (e : i ≤ L) :
    exp (ray p q L i) ≤ M := by
  have t := lt_of_lt_of_le (exp_pos p) a
  exact (exp_le_exp.mpr (ray_le ((le_log_iff_exp_le t).mpr a)
    ((le_log_iff_exp_le t).mpr b) u e)).trans (exp_log t).le

lemma ray_step (p q : ℝ) (L i : ℕ) :
    ray p q L (i+1) - ray p q L i = (q-p)/L := by
  simp only [ray,Nat.cast_add,Nat.cast_one]
  ring

def Rounds (p q : ℝ) (L : ℕ) (ε : ℝ) :=
  ∀ i ≤ L, ∃ d : ℕ, 0 < d ∧ |ray p q L i - log d| ≤ 50*ε

lemma rounded_exp (a : exp x ≤ M) (e : 0 ≤ ε) (s : 512*ε*M ≤ 1) (t : 1 ≤ M)
    {d : ℕ} (v : 0 < d) (g : |x - log d| ≤ 50*ε) : |exp x - d| ≤ 1/4 := by
  have w : 50*ε ≤ 1/2 := by nlinarith only [e,t,s,mul_le_mul_of_nonneg_left t e]
  have u : exp (log d) ≤ 2*M := by
    calc
      _ ≤ exp (x+50*ε) := exp_le_exp.mpr (by linarith only [(abs_le.mp g).1])
      _ ≤ 2*M := by
        rw [exp_add,mul_comm]
        exact mul_le_mul (by linarith only [Five.exp_estimate (by positivity) w,w])
          a (exp_pos _).le (by norm_num)
  have h := (exp_lip (a.trans (by linarith only [t])) u).trans
    (mul_le_mul_of_nonneg_right g (by linarith only [t] : (0:ℝ) ≤ 2*M))
  rw [exp_log (Nat.cast_pos.mpr v)] at h
  linarith only [h,s]

lemma eq_nat {i j : ℕ} (h : |(i:ℝ)-j| < 1) : i = j := by
  rcases lt_trichotomy i j with a | a | a
  · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from a)
    linarith only [t,(abs_lt.mp h).1]
  · exact a
  have t : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from a)
  linarith only [t,(abs_lt.mp h).2]

end ConvexMesh

#print axioms ConvexMesh.exp_lip
#print axioms ConvexMesh.ray_exp
#print axioms ConvexMesh.rounded_exp
#print axioms ConvexMesh.eq_nat

end FiveBox
end YMCS.Marked.FiniteLevel
