import PairProfile

/-!
# Parallel copies of a planar configuration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

def Layer (P : Plan m) (j : Axis) := Function.Injective P.pos ∧ ∀ i, P.pos i j = 0

def duplicate (P : Plan m) (j : Axis) (v : ℝ) := Space.joined P P (axis j v)

lemma Layer.turn (a : Layer P (cyc j₀)) : Layer (spin P) j₀ :=
  ⟨Elementary.spin_inj a.1,a.2⟩

lemma Layer.separate (a : Layer P j₀) (b : 0 < v) :
    Function.Injective (duplicate P j₀ v).pos := by
  intro i j e
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [duplicate,Space.joined,Fin.append_left,Fin.append_right] at e
  · exact congrArg _ (a.1 (add_right_cancel e))
  · have y := congrFun e j₀
    simp only [shift,Space.axial,a.2,zero_add] at y
    exact (b.ne' y).elim
  · have y := congrFun e j₀
    simp only [shift,Space.axial,a.2,zero_add] at y
    exact (b.ne y).elim
  exact congrArg _ (a.1 e)

lemma Layer.copy (a : Layer P i₀) (c : Layer P j₀) (e : i₀ ≠ j₀) (b : 0 < v) :
    Layer (duplicate P j₀ v) i₀ := by
  refine ⟨c.separate b,fun i => ?_⟩
  induction i using Fin.addCases <;>
    simp only [duplicate,Space.joined,Fin.append_left,Fin.append_right,shift,a.2,axis,if_neg e,add_zero]

lemma duplicate_turn (P : Plan m) (j : Axis) (v : ℝ) :
    spin (duplicate P (cyc j) v) = duplicate (spin P) j v := by
  unfold duplicate
  rw [Space.spin_joint]
  have y : axis (cyc j) v ∘ cyc = axis j v := by
    funext i; simp [axis]
  rw [y]

#print axioms Layer.turn
#print axioms Layer.separate
#print axioms Layer.copy
#print axioms duplicate_turn

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
