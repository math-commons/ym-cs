import CutProbe
/-!
# From a near-square to the six-step window by a convex secant
The linear error would be amplified by the mesh probe scale.
Using the tangent lower bound before extrapolation avoids this loss.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {Z : Surface} {h d m k i x : ℕ} {b : ℝ}

lemma Start.drop (s : Start Z h d m b) (v : Probe h m i) (p : 1 ≤ k) (q : k ≤ 3) :
    baseLine Z h (2*k) - slide Z h i (2*k) ≤ loss b m := by
  obtain ⟨w,a⟩ := s.sheet.slide_list i
  have u := (s.local_budget v).lower a p
  have z := (abs_le.mp (s.six (n:=2*k) (by omega) (by omega))).2
  have r : (k:ℝ) ≤ 3 := by exact_mod_cast q
  have g : 0 ≤ 3*allowance m + (16 * width b m)^2 := by
    have := s.scale.positive
    positivity
  unfold loss
  linarith only [u,z,mul_le_mul_of_nonneg_right r g]

theorem Start.lower (s : Start Z h d m b) (f : m ≤ h) (p : 1 ≤ k) (q : k ≤ 3)
    (u : 1 ≤ x) (w : x ≤ 3) :
    (d:ℝ) - price b m ≤ pt Z h (2*k) (2*x) := by
  have z := (abs_le.mp (s.six (n:=2*k) (by omega) (by omega))).1
  have a : (d:ℝ)-288*allowance m ≤ baseLine Z h (2*k) := by linarith only [z]
  by_cases e : x = 1
  · subst x
    rw [Nat.mul_one]
    exact (sub_le_sub_left s.scale.price_room _).trans a
  have v := probe s.scale.pos f
  let t := h*(2*x)-h*2
  have low : h ≤ t := by
    unfold t
    have y := Nat.mul_le_mul_left h (show 4 ≤ 2*x by omega)
    omega
  have high : t ≤ 4*h := by
    unfold t
    have y := Nat.mul_le_mul_left h (show 2*x ≤ 6 by omega)
    omega
  have c := v.lower (s.sheet.shifted (2*k)) (v.within.trans low) high a
    (s.drop v p q) s.scale.loss_nn
  have eq : h*2 + t = h*(2*x) := by
    unfold t
    exact Nat.add_sub_of_le (Nat.mul_le_mul_left _ (by omega))
  simp only [slide,eq] at c
  unfold pt
  linarith only [c,s.scale.lower_cost]

end SingleCut

#print axioms SingleCut.Start.drop
#print axioms SingleCut.Start.lower

end FiveBox
end YMCS.Marked.FiniteLevel
