import CloverShellLayoutDistinct
/-! A lower bound on one local energy is copied to at least i cubed distinct sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {e : Axis}
def Requires (r i : ℕ) (t : ℝ) (f : Probe) :=
  ∃ x : Site (board r i), ∀ U : Field (board r i), f.f (input U) ≠ 0 → t ≤ localHeat x U

set_option maxHeartbeats 500000 in
theorem forced_energy (h : 0 < i) (a₀ : Requires r i t f) (U : Field (board r i))
    (q : (fill r i f).f (input U) ≠ 0) : (i:ℝ)^3 * t ≤ energy U := by
  obtain ⟨x,b⟩ := a₀
  let V := board r i
  let u (y : Axis → Fin i) := x + repeatSite r V y
  have v : (∑ y : Axis → Fin i, t) = (i:ℝ)^3*t := by simp [Axis]
  have w : Function.Injective u := fun _ _ e => repeat_inj r h (add_left_cancel e)
  have l (y : Axis → Fin i) : t ≤ localHeat (u y) U := by
    have a := open_copy U q (y 2).isLt
    have c := open_copy _ a (y 0).isLt
    have e := b _ (open_copy _ c (y 1).isLt)
    rw [slide_heat,slide_heat,slide_heat] at e
    change t ≤ localHeat (x + displacement r V 1 (y 1).val + displacement r V 0 (y 0).val +
      displacement r V 2 (y 2).val) U at e
    rw [add_assoc x,add_assoc x] at e
    exact e
  rw [← v]
  refine (sum_le_sum fun y _ => l y).trans ?_
  let R := fun x : Site V => localHeat x U
  change (∑ y, R (u y)) ≤ energy U
  rw [← sum_image w.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => local_nn i U)).trans_eq ?_
  simp only [localHeat,sum_plaquettes]
end Unpaired

end YMCS.Marked.Shell
end
