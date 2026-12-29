import RectFiber
import DeckDescent
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
instance {a : Rect M N} : Finite (Translation a) :=
  Finite.of_injective Translation.step (by rintro ⟨x,h⟩ ⟨y,k⟩ rfl; rfl)

variable {a : Rect M N} (g : Translation a)

lemma Translation.unroll (V : Field N) : g.rev.roll (g.roll V) = V := by
  funext i
  apply congrArg V
  exact Prod.ext (neg_add_cancel_right _ _) rfl

lemma Translation.rev_finer : g.rev.finer l = (g.finer l).rev := by
  have h : Cells.start l (-g.step) = -Cells.start l g.step := by
    apply eq_neg_of_add_eq_zero_left
    rw [← cell_add,neg_add_cancel,cell_zero]
  have p : Function.Injective (Translation.step (a := a.finer l)) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ rfl; rfl
  exact p h

lemma Translation.roll_tree (Z : Field (fine l N)) (h : OnTree l N Z) :
    OnTree l N ((g.finer l).roll Z) := by
  refine tree_iff.mpr fun i => ?_
  exact tree_iff.mp h ⟨_,(g.roll_marked i.val.1 i.val.2).mpr i.property⟩

lemma Translation.roll_limit : Tendsto g.roll (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (g.turn i.1,i.2)).tendsto (1:Field N)

variable (a)

def Rect.lower (_a : Rect M N) (Z : Field N) : Field M :=
  fun i => Z (Rect.basepoint N i.1,i.2)

lemma Rect.fixed_lower (Z : Field (fine l N)) (h : ∀ g : Translation a, (g.finer l).roll Z = Z) :
    (a.finer l).copy ((a.finer l).lower Z) = Z := by
  funext i
  rcases i with ⟨y,j⟩
  obtain ⟨s,e⟩ := a.same_sheet ((a.finer l).back ((a.finer l).project y)).symm
  change Z (Rect.basepoint (fine l N) ((a.finer l).project y),j) = _
  rw [← e]
  exact congrFun (h s) (y,j)

lemma Rect.down_tree (Z : Field (fine l N)) (h : OnTree l N Z)
    (g : ∀ z : Translation a, (z.finer l).roll Z = Z) : OnTree l M ((a.finer l).lower Z) := by
  intro x
  have u := a.frame ((a.finer l).lower Z) (Rect.basepoint (fine l N) x)
  rw [a.fixed_lower Z g,(a.finer l).back] at u
  exact u.symm.trans (h _)

lemma Rect.copy_limit : Tendsto a.copy (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (a.project i.1,i.2)).tendsto (1:Field M)

lemma Rect.lower_limit : Tendsto a.lower (𝓝 1) (𝓝 1) := by
  exact tendsto_pi_nhds.mpr fun i => (continuous_apply (A := fun _ => SU)
    (Rect.basepoint N i.1,i.2)).tendsto (1:Field N)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
