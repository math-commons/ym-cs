import PairDirectional

/-!
# Fourth moment control by two successive spatial separations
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

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

lemma profile_compare (s : Scalar l r) (g : Theory l L φ) (x : StateWord)
    (e : Rel (reflected x) P) (h : Layer P 1) (j : 0 < τ) :
    ‖profile L φ x x‖^2 ≤ ‖plane l (duplicate P 1 (2*τ))‖ := by
  refine le_of_tendsto (any_axis s g x 1) ?_
  filter_upwards [eventually_ge_atTop (2*τ)] with v b
  have k : Rel (duplicate (reflected x) 1 v) (duplicate P 1 v) :=
    (e.slide (axis 1 v)).add e
  rw [← k.symm.view (h.separate ((mul_pos two_pos j).trans_le b)) l]
  exact h.vertical g j b

theorem fourth (s : Scalar l r) (g : Theory l L φ) (e : Multiples.Represents L φ R₀)
    (x : StateWord) (a : Layer (reflected x) 0) (b : Layer (reflected x) 1) (i : 0 < u) (j : 0 < τ) :
    ‖R₀ (profile L φ x x) (profile L φ x x)‖^2 ≤
      ‖plane l (duplicate (duplicate (reflected x) 1 (2*τ)) 0 (2*u))‖ := by
  refine le_of_tendsto ((Multiples.profile_limit s g e x x x x).norm.pow 2) ?_
  filter_upwards [copies x,eventually_ge_atTop (2*u)] with v h z
  exact (profile_compare s g _ h (b.copy a (by decide) ((mul_pos two_pos i).trans_le z)) j).trans
    (grid_bound a b g i j z)

#print axioms profile_compare
#print axioms fourth

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
