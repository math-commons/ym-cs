import CutLower
/-!
# Quantitative crossing of one spatial axis from three time samples
One-sided moment extrapolation and distant powers give the nine points.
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

variable {Z : Surface} {h d m k x n : ℕ} {b : ℝ}

lemma Start.long (s : Start Z h d m b) (p : 0 < n) (q : n ≤ 12*m)
    (u : 1 ≤ x) (w : x ≤ 3) : pt Z h n (2*x) ≤ b^3 := by
  have v : 0 ≤ baseLine Z h n := s.sheet.nonneg p 2
  exact (s.sheet.power n u).trans ((pow_le_pow_left₀ v (s.bounded p q) x).trans
    (pow_le_pow_right₀ s.scale.one w))

theorem Start.upper (s : Start Z h d m b) (p : 1 ≤ k) (q : k ≤ 3)
    (u : 1 ≤ x) (w : x ≤ 3) :
    pt Z h (2*k) (2*x) ≤ d+price b m := by
  have z : pt Z h 2 (2*x) ≤ d+288*allowance m := by
    have v := (abs_le.mp (s.six (n:=2*x) (by omega) (by omega))).2
    rw [pt,s.sheet.flip]
    change baseLine Z h (2*x) ≤ _
    linarith only [v]
  by_cases e : k = 1
  · subst k
    rw [Nat.mul_one]
    exact z.trans (by linarith only [s.scale.price_room])
  let n := 2*k-2
  have a : 0 < n := by unfold n; omega
  obtain ⟨_,A⟩ := s.sheet.samples (2*x)
  have y := distant_upper A s.scale.pos a
    (s.long (Nat.mul_pos a s.scale.pos) (Nat.mul_le_mul_right _ (by unfold n; omega)) u w)
  rw [show n+2 = 2*k by unfold n; omega] at y
  have := s.scale.one
  have : 0 ≤ b := by linarith
  exact y.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans s.scale.upper_cost)

theorem Start.cross (s : Start Z h d m b) (f : m ≤ h)
    (a : 1 ≤ k) (c : k ≤ 3) (u : 1 ≤ x) (w : x ≤ 3) :
    |pt Z h (2*k) (2*x) - d| ≤ price b m :=
  abs_le.mpr ⟨by linarith only [s.lower f a c u w],by linarith only [s.upper a c u w]⟩

end SingleCut

#print axioms SingleCut.Start.long
#print axioms SingleCut.Start.upper
#print axioms SingleCut.Start.cross

end FiveBox
end YMCS.Marked.FiniteLevel
