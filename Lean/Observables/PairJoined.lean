import PairTurn

/-!
# Centering two distant identical vertical pairs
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

lemma flat_pair (P : Plan m) (w : Period) (h : w 2 = 0) :
    shift (pair P P) w = pair (shift P w) (shift P w) := by
  refine congrArg (Plan.mk _) ?_
  funext i j
  induction i using Fin.addCases
  · simp only [pair,Fin.append_left,shift]
  simp only [pair,Fin.append_right,shift,Function.comp_apply,negateTime]
  split
  · subst j;rw [h,add_zero,add_zero]
  rfl

lemma center_join (p : Label) (t R : ℝ) :
    shift (Space.joined (atom p (clock t)) (atom p (clock t)) (axis 0 (2*R))) ![-R,1,0] =
      strip p t R := by
  refine congrArg₂ Plan.mk ?_ ?_
  · funext i
    fin_cases i <;> rfl
  funext i j
  fin_cases i <;> fin_cases j
  · change (0:ℝ)+2*R+ -R = R
    ring
  · change (0:ℝ)+0+1 = 1
    ring
  · change t+0+0 = t
    ring
  · exact zero_add (-R)
  · exact zero_add (1:ℝ)
  exact add_zero t

def probe (p : Label) (a : 0 < τ) := Elementary.point p (clock τ) a

lemma joined_norm (g : Theory l L φ) (p : Label) (a : 0 < τ) (b : 0 < u) :
    ‖φ (merge (probe p a) (probe p a) (2*u))‖^2 = rectangleValue l p τ u := by
  have h : Multiples.Apart (probe p a) (probe p a) (2*u) :=
    fun _ _ => lt_add_of_pos_right _ (mul_pos two_pos b)
  rw [Elementary.norm_point g,plane_translate l (pair_inj (merge _ _ _).upper
    (merge _ _ _).upper) ![-u,1,0],flat_pair _ _ rfl,merge,dif_pos h]
  change ‖plane l (pair (shift (Space.joined (atom p (clock τ)) (atom p (clock τ)) (axis 0 (2*u)))
    ![-u,1,0]) (shift (Space.joined (atom p (clock τ)) (atom p (clock τ)) (axis 0 (2*u)))
    ![-u,1,0]))‖ = _
  rw [center_join]
  rfl

#print axioms flat_pair
#print axioms center_join
#print axioms joined_norm

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
