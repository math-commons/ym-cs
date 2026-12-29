import PairParallel

/-!
# Interchanging two perpendicular duplications of a layer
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

lemma shift_stack (P : Plan m) (Q : Plan q) (w : Period) :
    shift (stack P Q) w = stack (shift P w) (shift Q w) := by
  unfold stack shift
  congr 1
  funext i j
  induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]

lemma exchange_order (P : Plan m) (i j : Axis) (s t : ℝ) :
    Rel (duplicate (duplicate P i s) j t) (duplicate (duplicate P j t) i s) := by
  let a := axis i s
  let b := axis j t
  change Rel (stack (shift (stack (shift P a) P) b) (stack (shift P a) P))
    (stack (shift (stack (shift P b) P) a) (stack (shift P b) P))
  have y : shift (shift P a) b = shift (shift P b) a := by
    unfold shift
    congr 1
    funext k d
    exact add_right_comm _ _ _
  rw [shift_stack,shift_stack,y]
  exact FourStrip.regroup ..

omit [CompleteSpace V] in
lemma grid_bound (a : Layer P 0) (b : Layer P 1) (g : Theory l L φ) (i : 0 < u) (j : 0 < τ)
    (h : 2*u ≤ v) :
    ‖plane l (duplicate (duplicate P 0 v) 1 (2*τ))‖ ≤
      ‖plane l (duplicate (duplicate P 1 (2*τ)) 0 (2*u))‖ := by
  rw [(exchange_order ..).view ((b.copy a (by decide) ((mul_pos two_pos i).trans_le h)).separate (mul_pos two_pos j)) l]
  exact (a.copy b (by decide) (mul_pos two_pos j)).horizontal g i h

#print axioms shift_stack
#print axioms exchange_order
#print axioms grid_bound

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
