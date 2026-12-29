import FourStripRelation

/-!
# Regrouping the four arbitrary lists along the spatial cut
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

variable {P' : Plan a} {D' : Plan b}

def quadSplit (m n a b : ℕ) :
    Fin ((m+n)+(a+b)) ≃ ((Fin m ⊕ Fin n) ⊕ (Fin a ⊕ Fin b)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)

def swapInner (m n a b : ℕ) : Fin ((m+n)+(a+b)) ≃ Fin ((m+a)+(n+b)) :=
  (quadSplit m n a b).trans ((Equiv.sumSumSumComm _ _ _ _).trans (quadSplit m a n b).symm)

lemma regroup (P : Plan m) (D : Plan n) (Q : Plan a) (R : Plan b) :
    Rel (stack (stack P D) (stack Q R)) (stack (stack P Q) (stack D R)) := by
  refine ⟨swapInner m n a b,?_,?_⟩
  all_goals
    intro i
    induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases <;>
      simp [stack,swapInner,quadSplit,Equiv.sumSumSumComm]

lemma mirror_stack (P : Plan m) (D : Plan n) :
    Space.reflect (stack P D) = stack (Space.reflect P) (Space.reflect D) := by
  unfold stack Space.reflect
  congr 1
  funext i
  induction i using Fin.addCases <;> simp

lemma shifted_pair (P : Plan m) (D : Plan n) (L t : ℝ) :
    stack (move (shift P (axis 0 L)) t) (Space.reflect (shift D (axis 0 L))) =
      shift (pair (move P t) D) (axis 0 L) := by
  unfold stack Space.reflect move pair shift
  congr 1
  funext i j
  induction i using Fin.addCases
  · simp only [Fin.append_left]
    ring
  simp only [Fin.append_right,Function.comp_apply,negateTime]
  by_cases b : j = 2
  · subst j
    simp [axis,show (2:Axis) ≠ 0 by decide]
  simp [b]

theorem spatial_cut {L t : ℝ}
    (h : Rel P (Space.joined x.data y.data (axis 0 L)))
    {z w : StateWord} (g : Rel D (Space.joined z.data w.data (axis 0 L))) :
    Rel (pair (move P t) D)
      (Space.joined (pair (move x.data t) z.data) (pair (move y.data t) w.data) (axis 0 L)) := by
  have r : Rel (pair (move P t) D)
      (stack (move (stack (shift x.data (axis 0 L)) y.data) t)
        (Space.reflect (stack (shift z.data (axis 0 L)) w.data))) :=
    (h.slide (clock t)).add g.mirror
  rw [stack_move,mirror_stack] at r
  have e := r.trans (regroup ..)
  rw [shifted_pair] at e
  exact e

#print axioms regroup
#print axioms mirror_stack
#print axioms shifted_pair
#print axioms spatial_cut

end YMCS.Marked.InfiniteBox.FourStrip
