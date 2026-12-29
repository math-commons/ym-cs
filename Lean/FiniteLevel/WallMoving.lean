import WallBarrier
/-!
# A vanishing wall margin suffices and the aspect-scaled excess characterizes rank
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
variable {b t : ℝ} {Y : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior (thermal)
variable {j : ℕ} {b c : ℝ} {f : ℕ → ℝ}

theorem wins.mono (w : wins l n m j b) (h : c ≤ b) : wins l n m j c := by
  obtain ⟨x,y⟩ := w
  exact ⟨x,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (signed_nonnegative n m j l).1)
    (pinned_nonnegative n m j x l).1) y⟩

def movingWalls (l : ℕ) (f : ℕ → ℝ) :=
  ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, wins l n m j (f n)

theorem movingWalls.rank (o : 0 < r) (u : movingWalls l f)
    (h : ∀ D : ℝ, 0 ≤ D → ∀ᶠ n in atTop, barrier r n D ≤ f n) :
    ThermalBound.Scalar l r := by
  by_contra no
  obtain ⟨D,p,v⟩ := wall_barrier o
  obtain ⟨n,⟨m,g⟩,a,d⟩ := (u.and_eventually (v.and (h D p))).exists
  obtain ⟨_,x,z⟩ := (g.and_eventually (a l no m)).exists
  exact z (x.mono d)

theorem moving_criterion (o : 0 < r)
    (h : ∀ D : ℝ, 0 ≤ D → ∀ᶠ n in atTop, barrier r n D ≤ f n)
    (p : Tendsto f atTop (𝓝 (1/((r:ℝ)+1)))) :
    movingWalls l f ↔ ThermalBound.Scalar l r := by
  refine ⟨fun u => u.rank o h,fun z => ?_⟩
  obtain ⟨b,v,w⟩ := (sharp_wall o).mpr z
  refine (w.and_eventually (p.eventually (gt_mem_nhds v))).mono ?_
  rintro n ⟨⟨m,u⟩,d⟩
  exact ⟨m,u.mono fun _ y => y.mono (le_of_lt d)⟩

def smallMargin (r n : ℕ) := 1/((r:ℝ)+1) + Real.sqrt (aspect n)

theorem small_margin (o : 0 < r) :
    movingWalls l (smallMargin r) ↔ ThermalBound.Scalar l r := by
  have w := (tendsto_nhdsWithin_iff.mp aspect_zero).1.sqrt
  rw [Real.sqrt_zero] at w
  apply moving_criterion o
  · intro D _
    have a := w.const_mul D
    rw [mul_zero] at a
    filter_upwards [a.eventually (gt_mem_nhds zero_lt_one)] with n h
    apply add_le_add_right
    have u : D * Real.sqrt (aspect n) < 1 := h
    have v := mul_le_mul_of_nonneg_right u.le (Real.sqrt_nonneg (aspect n))
    rw [mul_assoc,← sq,sq_sqrt (aspect_pos n).le,one_mul] at v
    exact v
  unfold smallMargin
  simpa only [add_zero] using w.const_add (1/((r:ℝ)+1))

#print axioms wins.mono
#print axioms movingWalls.rank
#print axioms moving_criterion
#print axioms small_margin

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
