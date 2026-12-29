import CutSheet
import ProbeCost
/-!
# One adjacent slice inherits a refined second reading
At the first and third times, the much coarser linear error suffices.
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

variable {Z : Surface} {h d m t i : ℕ} {b : ℝ}

lemma Start.edge (s : Start Z h d m b) (v : Probe h m i) (p : 0 < t)
    (a : baseLine Z h t ≤ d+allowance m) :
    slide Z h i t ≤ d+width b m := by
  have w : 0 ≤ baseLine Z h t := s.sheet.nonneg p 2
  have z : baseLine Z h t ≤ b := by
    linarith only [a,s.scale.base,s.scale.unit,s.scale.positive]
  have y : slide Z h (h*2) t - slide Z h 0 t ≤ b^2 := by
    have c := s.sheet.power t (by decide : 0 < 2)
    rw [show slide Z h (h*2) t = pt Z h t (2*2) by
      unfold slide pt; rw [show h*2+h*2=h*(2*2) by omega]]
    change pt Z h t (2*2) - baseLine Z h t ≤ b^2
    exact (sub_le_self _ w).trans (c.trans (pow_le_pow_left₀ w z 2))
  have e := v.upper s.scale.pos (s.sheet.shifted t) a y (sq_nonneg _)
  linarith only [e,s.scale.fits.2.1]

lemma Start.middle (s : Start Z h d m b) (v : Probe h m i) :
    (d:ℝ)-3*allowance m ≤ slide Z h i 2 := by
  let f (n : ℕ) := Z (h*2) (h+n)
  have c : Mid f := s.sheet.convex _
  have a : f 0 = baseLine Z h 1 := by
    simp only [f,baseLine,pt,Nat.add_zero,Nat.mul_one,s.sheet.flip (h*2) h]
  have w : f h = baseLine Z h 2 := by
    simp only [f,baseLine,pt,show h+h=h*2 by omega]
  have u : f (h+i) = slide Z h i 2 := by
    simp only [f,slide,← Nat.add_assoc,show h+h=h*2 by omega]
  have r := c (h-i) h (h+i) (by have := v.within; omega)
  have z := c.ceiling (b:=h) (i:=h-i) (E:=d+allowance m)
    (by rw [a]; linarith only [(abs_le.mp s.near.1).2])
    (by rw [w]; linarith only [(abs_le.mp s.near.2.1).2]) (by omega)
  rw [w,u] at r
  linarith only [z,r,(abs_le.mp s.near.2.1).1]

lemma Start.local_budget (s : Start Z h d m b) (v : Probe h m i) :
    LocalBudget (slide Z h i) d (width b m) (3*allowance m) :=
  ⟨s.edge v (by decide) (by linarith only [(abs_le.mp s.near.1).2]),s.middle v,
   s.edge v (by decide) (by linarith only [(abs_le.mp s.near.2.2).2]),
   s.scale.fits.1,s.scale.fits.2.2⟩

end SingleCut

#print axioms SingleCut.Start.edge
#print axioms SingleCut.Start.middle
#print axioms SingleCut.Start.local_budget

end FiveBox
end YMCS.Marked.FiniteLevel
