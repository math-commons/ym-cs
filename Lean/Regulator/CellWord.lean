import CellMarked
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

namespace System
variable (T : System β K j r)

theorem word {q : ℝ} (bound : terminal β K j r (reflected r f) ≤ q) (z : ∀ d, block r d f)
    (g : 2*(r+1) ≤ b) (u : b ≤ a) (v : a ≤ s) :
    T.W.word (units r s) (units r a) (units r b)
      (cost β K j s a b f) q := by
  obtain ⟨A,x,y⟩ := T.occupied a b (g.trans (u.trans v)) (z 2)
  refine ⟨A,x,?_⟩
  intro i hi
  rw [y i hi,switch_first,← units_span r i]
  obtain ⟨B,x₁,y₁⟩ := T.occupied (span r i) b (g.trans u) (after_first z i).1
  refine ⟨B,x₁,?_⟩
  intro k hk
  rw [y₁ k hk,switch_second,← units_span r k]
  obtain ⟨D,x₂,y₂⟩ := T.occupied (span r i) (span r k) g
    (after_second (after_first z i).2 k)
  exact ⟨D,x₂,T.return_trip bound z i k hi hk D (y₂ 1 (by decide))⟩

include T in
theorem realize {q : ℝ} (bound : terminal β K j r (reflected r f) ≤ q) (z : ∀ d, block r d f)
    (g : 2*(r+1) ≤ b) (u : b ≤ a) (v : a ≤ s) :
    Realization (r+1)
      (cost β K j (r+1) (2*(r+1)) (2*(r+1)) .empty)
      (cost β K j (2*(r+1)) (2*(r+1)) (2*(r+1)) .empty)
      (cost β K j s a b .empty) (cost β K j s a b f)
      q := by
  refine ⟨T.W,_,_,_,units_mesh (g.trans (u.trans v)),units_mesh (g.trans u),units_mesh g,
    units_hi g,units_mono u _,units_mono v _,?_,?_,?_,fun _ => T.word bound z g u v⟩
  · rw [T.eq,ticks_one,ticks_two]
  · rw [T.eq,ticks_two]
  rw [T.eq,ticks_units,ticks_units,ticks_units]

end System

end Chart

end Bridge

end
end YMCS.Torus
