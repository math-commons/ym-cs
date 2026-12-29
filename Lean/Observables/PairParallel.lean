import PairLayer

/-!
# Moving two parallel identical copies apart contracts their correlation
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

lemma Layer.temporal (a : Layer P 2) (v u : ℝ) :
    shift (duplicate P 2 v) (clock (-u)) =
      pair (move (move P u) (v-2*u)) (move P u) := by
  refine congrArg (Plan.mk _) ?_
  funext i j
  induction i using Fin.addCases <;>
    simp only [duplicate,Space.joined,shift,move,Function.comp_apply,
      Fin.append_left,Fin.append_right,axis,negateTime,clock] <;>
    by_cases w : j = 2 <;> simp [w,a.2]
  ring

omit [CompleteSpace V] in
lemma Layer.temporal_bound (a : Layer P 2) (g : Theory l L φ) (i : 0 < u) (b : 2*u ≤ v) :
    ‖plane l (duplicate P 2 v)‖ ≤ ‖plane l (duplicate P 2 (2*u))‖ := by
  have f : Upper (move P u) := by
    refine ⟨fun _ _ e => a.1 (add_right_cancel e),fun j => ?_⟩
    simpa [move,shift,clock,a.2] using i
  let x : StateWord := ⟨m,_,f⟩
  let t : ℝ≥0 := ⟨v-2*u,sub_nonneg.mpr b⟩
  have y := norm_inner_le_norm (𝕜:=ℂ) (φ x) (L.T t (φ x))
  have z := y.trans (mul_le_mul_of_nonneg_left (L.contract _ _) (norm_nonneg _))
  rw [← sq,g.shifts.2,Elementary.norm_pair g,Elementary.norm_point g] at z
  rw [plane_translate l (a.separate ((mul_pos two_pos i).trans_le b)) (clock (-u)),a.temporal,
    plane_translate l (a.separate (mul_pos two_pos i)) (clock (-u)),a.temporal,sub_self,move_zero]
  exact z

lemma Layer.cycle (a : Layer P (cyc j₀)) (l : ℕ) (b : 0 < v) :
    plane l (duplicate P (cyc j₀) v) = plane l (duplicate (spin P) j₀ v) := by
  rw [← Elementary.rotate_plane l (a.separate b),duplicate_turn]

omit [CompleteSpace V] in
lemma Layer.horizontal (a : Layer P 0) (g : Theory l L φ) (i : 0 < u) (b : 2*u ≤ v) :
    ‖plane l (duplicate P 0 v)‖ ≤ ‖plane l (duplicate P 0 (2*u))‖ := by
  have d : Layer P (cyc 2) := a
  exact le_trans (congrArg norm (d.cycle l ((mul_pos two_pos i).trans_le b))).le
    ((d.turn.temporal_bound g i b).trans_eq (congrArg norm (d.cycle l (mul_pos two_pos i)).symm))

omit [CompleteSpace V] in
lemma Layer.vertical (a : Layer P 1) (g : Theory l L φ) (i : 0 < u) (b : 2*u ≤ v) :
    ‖plane l (duplicate P 1 v)‖ ≤ ‖plane l (duplicate P 1 (2*u))‖ := by
  have d : Layer P (cyc 0) := a
  exact le_trans (congrArg norm (d.cycle l ((mul_pos two_pos i).trans_le b))).le
    ((d.turn.horizontal g i b).trans_eq (congrArg norm (d.cycle l (mul_pos two_pos i)).symm))

#print axioms Layer.temporal
#print axioms Layer.temporal_bound
#print axioms Layer.cycle
#print axioms Layer.horizontal
#print axioms Layer.vertical

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
