import CloverShellOpLayer
/-! Reflections in a transverse direction commute with concatenation, including link reversal on the reflecting axis. -/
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

variable {e : Axis}

lemma later_view (q : e ≠ 2) (s j : ℕ) (b : Bool) (U : Input) :
    later s (view r j b e U) = view r j b e (later s U) := by
  funext z
  have w : atRow r j b e (advance s z.1) z.2 = advance s (atRow r j b e z.1 z.2) := by
    funext t
    by_cases u : t = e
    · subst t
      simp [advance,atRow,q]
    simp only [advance,atRow,if_neg u]
  simp only [later,view,w]

lemma expand_empty (e : Axis) (r i : ℕ) : expand r e i .empty = .empty := by
  apply same
  intro U
  simp [expand,Torus.Bridge.Strip.Mask.empty]

lemma expand_follow (q : e ≠ 2) (m r i : ℕ) (f g : Probe) :
    expand r e i (follow m f g) = follow m (expand r e i f) (expand r e i g) := by
  apply same
  intro U
  simp only [follow,Torus.Bridge.Strip.Mask.mul,Torus.Bridge.Strip.Mask.pull,expand,
    later_view q,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

end Unpaired

end YMCS.Marked.Shell
end
