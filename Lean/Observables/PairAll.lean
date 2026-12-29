import PairCutoff

/-!
# A strict two-height finite-volume test for all sectors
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

def PassAll (l r n : ℕ) (α ε : ℝ) :=
  ∃ (p : Label) (t s₁ s₂ b C : ℝ), 0 < t ∧ 0 ≤ b ∧ 0 ≤ C ∧
    Room (layout p t s₁ s₂) (2*n) ∧ Room (siteWord p 1) (2*n) ∧
    allowance l r n b α ε C p t s₁ s₂ < 3*b^4 - 4*b^3*(C*(r*higher l (2*n) ε p 1))

lemma drop (p : Label) (a : 0 < τ)
    (d : ‖h.single Q₀ p one_pos‖^2 < ‖h.single Q₀ p a‖^2) : h.Physical Q₀ := by
  let x := h.single Q₀ p a
  apply selected_physical
  refine ⟨_,CommonTime.delta_excited (h.flow Q₀) x,fun e => ?_⟩
  have t : ‖x‖ ≤ ‖h.single Q₀ p one_pos‖ :=
    (congrArg norm (sub_eq_zero.mp e)).le.trans (h.after Q₀ p a one_pos)
  exact d.not_ge (pow_le_pow_left₀ (norm_nonneg _) t _)

theorem pass_all (t : Ready l E n ε) (a : PassAll l r n (E n) ε) (w : Probability Q₀) :
    h.Physical Q₀ := by
  obtain ⟨p,τ,s₁,s₂,b,C,x,y,z,f,j,g⟩ := a
  have u := lower_response h w p x t f y z g
  exact drop h p x ((upper_response h w p one_pos t.pair j).trans_lt
    (lt_of_mul_lt_mul_left u z))

#print axioms drop
#print axioms pass_all

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
