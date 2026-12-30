import WOffsetChart
/-! Stability in both directions requires no simultaneous choice of the two slab widths. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t : ℝ}
    {X Y : ℕ → ℕ} {u : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)}

variable (D : Setting M b₀ k X Y θ α γ)
    (y : t ∈ Set.Ioo (0:ℝ) 1) (h : Near (span M) atTop u t)
    {z : Area} (d : Separated α γ z)
    (l : Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z))
    (m : Tendsto (fun i => chart (M i) (w i)) atTop (𝓝 z))

include D y h d l m

theorem Setting.stable :
    Tendsto (fun i => ratio M b₀ k X Y u i (v i) - ratio M b₀ k X Y u i (w i)) atTop
      (𝓝 0) := by
  have i := D.axis StripFrame.first d.1 y h
    (from_chart D.cube 0 (fun n => (w n).1) D.b.1 d.1 m.fst_nhds)
    (from_chart D.cube 0 (fun n => (v n).1) D.b.1 d.1 l.fst_nhds) v
  have j := D.axis StripFrame.second d.2 y h
    (from_chart D.cube 1 (fun n => (w n).2) D.b.1 d.2 m.snd_nhds)
    (from_chart D.cube 1 (fun n => (v n).2) D.b.1 d.2 l.snd_nhds) w
  simpa only [first_slot,second_slot,Prod.mk.eta,sub_add_sub_cancel,add_zero] using i.add j

#print axioms Setting.stable

end YMCS.Torus.WilsonLoop.Time.Separation
