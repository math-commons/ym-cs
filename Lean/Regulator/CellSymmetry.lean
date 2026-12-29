import CellPrice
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


def first : Perm := Equiv.swap 0 2
def second : Perm := Equiv.swap 1 2

theorem switch_first (s a b : ℕ) (f : Probe) :
    cost β K j s a b f = cost β K j a s b (relabel first f) := by
  have e : dim s a b = dim a s b ∘ first := by funext i; fin_cases i <;> rfl
  unfold cost
  rw [e,Rigid.change_axes]

theorem switch_second (s a b : ℕ) (f : Probe) :
    cost β K j s a b f = cost β K j b a s (relabel second f) := by
  have e : dim s a b = dim b a s ∘ second := by funext i; fin_cases i <;> rfl
  unfold cost
  rw [e,Rigid.change_axes]

lemma empty_swap (s a b : ℕ) :
    cost β K j s a b .empty = cost β K j a s b .empty :=
  switch_first s a b _

lemma empty_cycle (s a b : ℕ) :
    cost β K j s a b .empty = cost β K j b s a .empty :=
  (empty_swap s a b).trans (switch_second a s b _)

lemma after_first (h : ∀ d, block r d f) (i : ℕ) :
    block r 2 (relabel first (expand r 2 i f)) ∧
    block r 1 (relabel first (expand r 2 i f)) :=
  ⟨((h 0).next (by decide : (2 : Axis) ≠ 0) i).rename first,
    ((h 1).next (by decide : (2 : Axis) ≠ 1) i).rename first⟩

lemma after_second (h : block r 1 f) (i : ℕ) :
    block r 2 (relabel second (expand r 2 i f)) :=
  (h.next (by decide : (2 : Axis) ≠ 1) i).rename second

end Chart

end Bridge

end
end YMCS.Torus
