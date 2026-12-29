import PairAll

/-!
# Allowing independent errors on the two readings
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

open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

lemma budget_le (r : ℕ) (b : 0 ≤ u) (α : ℝ) (e : 0 ≤ ε) (x : X ≤ X₀)
    (p : 0 ≤ Y₀) (y : Y₀ ≤ Y) :
    budget r u α ε X₀ Y₀ ≤ budget r u α ε X Y := by
  unfold budget
  gcongr

lemma cap_le (i : 0 ≤ C) (b : 0 ≤ Y)
    (w : C^4 * ‖FiniteRead.octet l P n‖ ≤ Y^4) : C * cap l P n ≤ Y := by
  refine (pow_le_pow_iff_left₀ (mul_nonneg i (cap_nn ..)) b (by decide : 4 ≠ 0)).mp ?_
  rwa [mul_pow,cap_power]

lemma budget_limit (r : ℕ) (b X Y : ℝ) (t : Tendsto E atTop (𝓝 0))
    (v : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun n => budget r b (E n) (B n) X Y) atTop
      (𝓝 (r*(Y^4 - 4*b^3*X + 3*b^4))) := by
  have a := ((((t.const_mul 12).rexp.mul_const Y).pow 4).sub
    (((v.mul_const Y).const_sub X).const_mul (4*b^3))).add_const (3*b^4)
  simpa only [mul_zero,exp_zero,one_mul,zero_mul,sub_zero,budget] using a.const_mul (r:ℝ)

def Margin (r : ℕ) (X Y : ℝ) :=
  ∃ b : ℝ, 0 ≤ b ∧ r*(Y^4 - 4*b^3*X + 3*b^4) < 3*b^4

lemma exact_margin (r : ℕ) (a : 0 < X) : Margin r X X :=
  ⟨X,a.le,by rw [show X^4-4*X^3*X+3*X^4=0 by ring,mul_zero];positivity⟩

#print axioms budget_le
#print axioms cap_le
#print axioms budget_limit
#print axioms exact_margin

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
