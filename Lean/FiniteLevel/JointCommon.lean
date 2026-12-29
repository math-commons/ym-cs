import JointLoops
/-!
# One pattern of signs across an unbounded sequence of aspects
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


open ThinDisk
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open InfiniteBox

namespace Reduced
open ThinDisk.Collective

open Pack (finiteRank)

lemma late_single (q : finiteRank l) (C : ∀ n m j, Spatial (spatial n m j)) :
    ∀ᶠ n in atTop, singlePass l (trial n) (n:=n) (C n) := by
  obtain ⟨r,_,h⟩ := q
  filter_upwards [Collective.growing.eventually (eventually_ge_atTop (r:ℝ)),
    eventually_gt_atTop 0] with n g v
  have a : (r:ℝ) < (trial n:ℝ)+1/4 := by
    have b : (r:ℝ) ≤ trial n := g.trans (Nat.le_ceil _)
    linarith
  obtain ⟨m,u⟩ := (late_bound h a (n:=n) (thin v)).exists
  exact ⟨m,((u.and (part_positive _ (grid_even m) l n 2)).mono
    fun j w => incompatible (C n m j) w.1 w.2).frequently⟩

theorem single_growth (C : ∀ n m j, Spatial (spatial n m j)) :
    (∃ᶠ n in atTop, singlePass l (trial n) (n:=n) (C n)) ↔ finiteRank l :=
  ⟨fun g => sufficient (g.mono fun _ a => a.pinned),fun h => (late_single h C).frequently⟩

theorem common (C : ∀ n m j, Fin k → Spatial (spatial n m j)) :
    (∃ S, ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop,
      CapSignal.part (regularGrid m) l n 2 j < 8 * testPrice (trial n) * (2:ℝ)^k *
        excess (n:=n) (m:=m) (j:=j) l (trial n) (C n m j) S) ↔ finiteRank l := by
  constructor
  · rintro ⟨S,w⟩
    apply (prescribed_growth C).mp
    exact w.mono fun n ⟨m,e⟩ => ⟨m,S,e⟩
  intro q
  apply pigeon
  filter_upwards [large q] with n u
  obtain ⟨m,z⟩ := u.exists
  obtain ⟨S,h⟩ := pigeon (z.mono fun j a => a k (C n m j))
  exact ⟨S,m,h⟩

#print axioms late_single
#print axioms single_growth
#print axioms common
end Reduced
end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
