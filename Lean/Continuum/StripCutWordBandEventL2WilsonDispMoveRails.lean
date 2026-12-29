import StripCutWordBandEventL2WilsonDispMoveUniform
/-! Use both parallel sides to prescribe an orientation. The exponential still charges the full perimeter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

variable {μ₀ : Measure (Links N)} [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

lemma parallel (x y : Plane.Base N) (o : Fin 2)
    (m : ℕ) (p : 0 < m) (q : Disjoint (side x o m) (side y o m))
    (f : ∀ z : Plane.Base N, Set.InjOn (lineEdge z o) (↑(Finset.range m)))
    (h : side x o m ∪ side y o m ⊆ E) (u : 2*d ≤ 3*r) :
    ∃ z, damping μ₀ r E ≤ response (μ₀.map (stripLoop z o d)) (2*m) := by
  have j (z : Plane.Base N) : (side z o m).card = m := by
    rw [side,card_image_of_injOn (f z),card_range]
  have a : (side x o m ∪ side y o m).card = 2*m := by
    rw [card_union_of_disjoint q,j,j,two_mul]
  have b := card_pos.mp (show 0 < (side x o m ∪ side y o m).card by omega)
  obtain ⟨e,t,v⟩ := universal_edge (μ₀:=μ₀) r b
  obtain ⟨z,w⟩ := v d u
  have eq : e.2 = o := by
    rcases mem_union.mp t with l|l <;> obtain ⟨i,_,rfl⟩ := mem_image.mp l <;> rfl
  rw [a,eq] at w
  exact ⟨z,(damping_anti h r).trans w⟩

theorem rails (x : Plane.Base N) (p : 0 < m) (a : m < (N 0).val)
    (q : 0 < n) (b : n < (N 1).val) (u : 2*d ≤ 3*r) :
    (∃ z, damping μ₀ r (boundary x m n) ≤ response (μ₀.map (stripLoop z 0 d)) (2*m)) ∧
    (∃ z, damping μ₀ r (boundary x m n) ≤ response (μ₀.map (stripLoop z 1 d)) (2*n)) := by
  constructor
  · apply parallel x (advance 1 n x) _ _ p (horizontal _ _ q b) (fun z => inject_x z a) _ u
    intro e h
    simp only [boundary,mem_union] at *
    tauto
  apply parallel x (advance 0 m x) _ _ q (vertical _ _ p a) (fun z => inject_y z b) _ u
  intro e h
  simp only [boundary,mem_union] at *
  tauto

end Spatial

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
