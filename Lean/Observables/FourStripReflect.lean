import FourStripGroup

/-!
# Matching the two orientations of the reflected pairs, including their heights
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

def offset (L t B : ℝ) := axis 0 L + clock (-(2*B+t))

lemma offset_left (P : Plan m) (L t B : ℝ) :
    shift (move P B) (offset L t B) = move (shift P (axis 0 L)) (-(t+B)) := by
  unfold move shift
  congr 1
  funext j i
  simp only [offset,Pi.add_apply,clock]
  split <;> ring

lemma offset_right (P : Plan m) (D : Plan n) (s t B : ℝ) :
    Rel (pair (move P t) (move D s))
      (move (Space.reflect (move (pair (move D (s+t)) P) B)) (t+B)) := by
  have v : move (Space.reflect (move (pair (move D (s+t)) P) B)) (t+B) =
      stack (Space.reflect (move D s)) (move P t) := by
    unfold stack Space.reflect move shift pair
    congr 1
    funext i j
    induction i using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Function.comp_apply,negateTime,clock] <;>
      split <;> ring
  rw [v]
  exact flip (move P t) (Space.reflect (move D s))

lemma move_join (P : Plan m) (D : Plan n) (L t B : ℝ) :
    move (Space.joined (move P B) (Space.reflect (move D B)) (offset L t B)) (t+B) =
      stack (shift P (axis 0 L)) (move (Space.reflect (move D B)) (t+B)) := by
  change move (stack (shift (move P B) (offset L t B)) _) _ = _
  have a := offset_left P L t B
  rw [stack_move,a,move_add,neg_add_cancel,move_zero]

lemma sideways {Q : Plan a} {R : Plan b} (l : ℕ) (L s t B : ℝ)
    (h : Function.Injective (Space.joined (pair (move P (s+t)) D)
      (pair (move Q t) (move R s)) (axis 0 L)).pos) :
    Space.corr l (pair (move P (s+t)) D) (pair (move Q t) (move R s)) (axis 0 L) =
      Space.corr l (move (pair (move P (s+t)) D) B)
        (Space.reflect (move (pair (move R (s+t)) Q) B)) (offset L t B) := by
  have z : Rel (Space.joined (pair (move P (s+t)) D)
      (pair (move Q t) (move R s)) (axis 0 L))
      (move (Space.joined (move (pair (move P (s+t)) D) B)
        (Space.reflect (move (pair (move R (s+t)) Q) B)) (offset L t B)) (t+B)) := by
    rw [move_join]
    exact (Rel.refl (shift (pair (move P (s+t)) D) (axis 0 L))).add (offset_right Q R s t B)
  have p := z.valid h
  have q := plane_translate l (show Function.Injective
    (Space.joined (move (pair (move P (s+t)) D) B)
      (Space.reflect (move (pair (move R (s+t)) Q) B)) (offset L t B)).pos
      from fun _ _ e => p (congrArg (· + clock (t+B)) e)) (clock (t+B))
  exact (z.view h l).trans q.symm

#print axioms offset_left
#print axioms offset_right
#print axioms move_join
#print axioms sideways

end YMCS.Marked.InfiniteBox.FourStrip
