import PairFaces

/-!
# Turning the four clovers on one face into a norm in the transverse direction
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

open Space (joined axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

def strip (p : Label) (t R : ℝ) : Plan 2 :=
  ⟨fun _ => p, ![![R,1,t], ![-R,1,t]]⟩

def across (p : Label) (t R : ℝ) : Plan 2 :=
  ⟨fun _ => backLabel p, ![![1,t,R], ![1,-t,R]]⟩

lemma across_upper (p : Label) (a : 0 < τ) (b : 0 < u) : Upper (across p τ u) := by
  constructor
  · intro i j h
    have k := congrFun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | simp [across] at k; linarith
  intro i
  fin_cases i <;> exact b

lemma across_rel (p : Label) (t R : ℝ) :
    Rel (spin (pair (strip p t R) (strip p t R))) (pair (across p t R) (across p t R)) := by
  refine ⟨Equiv.swap 1 2,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  intro i
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma across_advance (p : Label) (t R v : ℝ) :
    move (across p t R) v = across p t (R+v) := by
  refine congrArg (Plan.mk _) ?_
  funext i j
  fin_cases i <;> fin_cases j <;> simp [across,clock]

#print axioms across_upper
#print axioms across_rel
#print axioms across_advance

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
