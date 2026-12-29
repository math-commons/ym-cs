import PairTangent

/-!
# Reweighting at any rank controls every quartic tangent error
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

variable {s₁ s₂ : ℝ} {w₁ w₂ : ι → ℝ}
open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

lemma change_ratio (w : Probability Q₀) (f : Fin d → ℝ) (b : ℝ) :
    remainder b (∑ i, Q₀ i * f i) ≤
      r * ((∑ i, h.S.weight i * (f i)^4) - 4*b^3*(∑ i, h.S.weight i * f i) + 3*b^4) := by
  have v : Probability h.S.weight :=
    ⟨fun i => (h.S.weight_pos i).le,h.S.total_weight h.scalar h.theory h.rep⟩
  calc
    _ ≤ ∑ i, Q₀ i * remainder b (f i) := by
      rw [remainders w,remainder]
      gcongr
      exact mean_fourth w f
    _ ≤ ∑ i, (r*h.S.weight i) * remainder b (f i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (weight_ratio h w i) (remainder_nn ..)
    _ = _ := by rw [← remainders v,mul_sum];exact sum_congr rfl fun _ _ => mul_assoc ..

lemma rescale (w : Fin d → ℝ) (f : Fin d → ℝ) (C : ℝ) :
    ∑ i, w i * (C*f i) = C * ∑ i, w i * f i := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem tangent (w : Probability Q₀) (p : Label) (a : 0 < τ) (b C : ℝ)
    (u : Stable l E n) (v : Room (layout p τ s₁ s₂) (2*n)) :
    remainder b (C*‖h.single Q₀ p a‖^2) ≤
      r * ((C*(exp (12*E n)*cap l (layout p τ s₁ s₂) (2*n)))^4 -
        4*b^3*(C*‖InfiniteBox.gram l (layout p τ s₁ s₂) (layout p τ s₁ s₂)‖) + 3*b^4) := by
  rw [selected_average h w,← rescale,← layout_mean h p a s₁ s₂,← rescale]
  refine (change_ratio h w (fun i => C*component h p a i) b).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [mul_pow C,rescale]
  gcongr
  exact components_bound h u p a v

#print axioms change_ratio
#print axioms rescale
#print axioms tangent

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
