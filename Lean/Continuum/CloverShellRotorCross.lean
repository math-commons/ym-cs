import CloverShellRotorSine
/-! A spread plaquette is trivial or exactly one coarse plaquette, even for a wrapping edge. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open scoped Matrix.Norms.L2Operator
open Forest ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_nn)
variable {N : Shape} {Y : Field N} {p C B : ℝ}

lemma crossing_side (x : Site (fine l M)) {i j : Axis} (a : i ≠ j) :
    crossing l M (Torus.step x i,j) ↔ crossing l M (x,j) := by
  simp [crossing,crosses,residue,Torus.step,Pi.single_eq_of_ne a.symm]

theorem spread_face (V : Field M) (x : Site (fine l M)) (i j : Axis) :
    face (spread l V) x i j =
    if crossing l M (x,i) ∧ crossing l M (x,j) then face V (parent l M x) i j else 1 := by
  by_cases e : i = j
  · subst j
    have f {N : Shape} (W : Field N) (y : Site N) : face W y i i = 1 := by
      unfold face
      group
    simp [f]
  by_cases a : crossing l M (x,i) <;> by_cases b : crossing l M (x,j) <;>
    simp [face,spread,ScoreRows.Propagation.Assembly.Moving.Retained.down,parent_crossing,crossing_side x e,crossing_side x (Ne.symm e),a,b]

end
end YMCS.Torus.Vacuum.Comparison
