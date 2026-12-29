import TwinPoincare
/-!
# Uniform control of the excess by the noise lost at a single physical step
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


theorem save (l : ℕ+) (n j : ℕ) (hb : 0 ≤ β) {r : ℕ} (hr : 0 < r)
    (J : Laws (Cells.fine l (Thermal.grid l M j))) :
    let T := Axes.project l M j
    let I := J.out (Comparison.Cut.whole l (Thermal.grid l M j)) (rate_nn l β j)
    cost n T I ≤ ‖I.trace‖^2 + penalty M β r * (cost n (predicted l T) J - cost n T I) := by
  intro T I
  have h : 0 ≤ level l β j := by unfold level; positivity
  have p : Continuous T := (project_ok l M j).1
  have q : Carries T := project_carries l M j
  apply poincare p.measurable
  intro G
  obtain ⟨U,u,v⟩ := lift l G j hr hb
  have e : 2 * max (level l β j/1) 0 * tax U ≤ charge M β r := by
    rw [div_one,max_eq_left h]
    exact v
  rw [← u,penalty,mul_assoc]
  exact walk r n T I (T U) (fun H => dissipate p q (rate_nn l β j) e J n H)

theorem depth_uniform (l : ℕ+) (m : ℕ) {r : ℕ} (hr : 0 < r)
    (k : ℤ) (hb : 0 ≤ β) (M : Shape) (h : j < n) :
    before m l k n β M j ≤ ‖(RegularCover.observed l 1 k n β M).trace‖^2 +
      penalty M β r * (after m l k n β M j - before m l k n β M j) := by
  rw [← same_trace l k β M h.le,before,next l k β M h]
  exact save l m j hb hr (stage l k n β M (j+1))

#print axioms depth_uniform
#print axioms save

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
