import LevelCellCost
/-!
# Comparing the four scalar normalizations in their own identity units
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open MeasureTheory YMCS.Terminal
variable {G : Logs} {h s : Shape3} {H : ℕ} {b c e : ℝ}

/-- b includes the complete fine scalar per fundamental volume.
c includes the last, shape-independent change in these units. -/
structure Endpoint (G : Logs) (k : ℕ) (h s : Shape3) (b c : ℝ)
    (z : ℂ) : Prop where
  value : |G (h*s) - (vol (h*s) * b + vol s * c + log ‖z‖)| ≤ fee k / 2

theorem difference {z w : ℂ}
    (a : Endpoint G k h s b c z) (d : Endpoint G k little s b e w) :
    |G (h*s) - G s - (vol s * ((vol h - 1)*b + (c-e)) + log ‖z‖ - log ‖w‖)| ≤ fee k := by
  have x := abs_le.mp a.value
  have y := abs_le.mp d.value
  rw [vol_mul] at x
  rw [show little*s=s from one_mul s] at y
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2]

inductive Cell (G : Logs) (k H : ℕ) (h s : Shape3) : Prop where
  | integral {X Y : Type} [TopologicalSpace X] [CompactSpace X]
      [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
      [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      [Group Y] [MeasurableMul Y]
      {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
      {p : Path X} {q : Path Y} {ι κ : Type} [Fintype ι] [Fintype κ]
      {b c e : ℝ}
      (data : Inputs μ ν p q ι κ k (densityFactor k H) (vol s) (fee k) k (fee k) 18)
      (scaled1 : Endpoint G k h s b c (p.z μ 1))
      (scaled0 : Endpoint G k little s b e (p.z μ 0))
      (base1 : Endpoint G k h little b c (q.z ν 1))
      (base0 : Endpoint G k little little b e (q.z ν 0)) :
      Cell G k H h s

theorem Cell.read (d : Cell G k H h s) (i : 2 ≤ k) (size : (H:ℝ)^3 ≤ k)
    (w : slack k ≤ tolerance (2*k)) (a : Boxes s) : Certified G (2*k) h s := by
  cases d with
  | integral data s1 s0 b1 b0 =>
    have y := difference b1 b0
    rw [show h*little=h from mul_one h,show vol little=1 by norm_num [vol,little],one_mul] at y
    have f : 2 ≤ ‖(k:ℂ)‖ := by rw [Complex.norm_natCast];exact_mod_cast i
    exact .read data (by decide) f (by unfold fee; positivity) (difference s1 s0) y
      (cell_cost i w (vol_bound a) size)

#print axioms difference
#print axioms Cell.read

end YMCS.Level
