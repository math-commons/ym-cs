import PairSlack

/-!
# The exact ratio threshold for the quartic test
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

lemma tangent_optimal (a : 1 < (r:ℝ)) (p : 0 < X) (Y : ℝ) :
    Margin r X Y ↔ r*Y^4 < (r-1:ℝ)*((r:ℝ)*X/(r-1:ℝ))^4 := by
  let m := (r:ℝ)-1
  have e : 0 < m := sub_pos.mpr a
  let b := (r:ℝ)*X/m
  have v : m*b = r*X := mul_div_cancel₀ _ e.ne'
  constructor
  · rintro ⟨u,_,y⟩
    have q := mul_nonneg e.le (remainder_nn u b)
    unfold remainder at q
    change (r:ℝ)*Y^4 < m*b^4
    have k := congrArg (fun x : ℝ => 4*u^3*x) v
    unfold m at q k ⊢
    linarith only [q,k,y]
  intro y
  refine ⟨b,by unfold b;positivity,?_⟩
  change (r:ℝ)*Y^4 < m*b^4 at y
  have k := congrArg (fun x : ℝ => 4*b^3*x) v
  unfold m at y k
  linarith only [y,k]

lemma ratio_many (a : 1 < (r:ℝ)) (p : 0 < X) (Y : ℝ) :
    Margin r X Y ↔ ((r:ℝ)-1)^3*Y^4 < (r:ℝ)^3*X^4 := by
  have e := sub_pos.mpr a
  have z : 0 < (r:ℝ) := by linarith
  rw [tangent_optimal a p]
  rw [← mul_lt_mul_iff_right₀ (show 0 < ((r:ℝ)-1)^3 by positivity)]
  rw [show ((r:ℝ)-1)^3*((r-1:ℝ)*((r:ℝ)*X/(r-1:ℝ))^4) =
    (r:ℝ)*(r^3*X^4) by field_simp]
  rw [mul_left_comm,mul_lt_mul_iff_right₀ z]

lemma ratio_one (p : 0 < X) (Y : ℝ) : Margin 1 X Y := by
  obtain ⟨b,c,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_mul_const p).eventually
      (eventually_gt_atTop (Y^4)))).exists
  refine ⟨b,c.le,?_⟩
  rw [Nat.cast_one,one_mul]
  linarith [show 0 ≤ Y^4 by positivity]

#print axioms tangent_optimal
#print axioms ratio_many
#print axioms ratio_one

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
