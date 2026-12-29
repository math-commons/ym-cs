import PairScale

/-!
# Uniform short-distance coefficient for arbitrary varying sector weights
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

variable {X Y X₀ Y₀ : ℝ}

lemma budget_continuous (r : ℕ) (b α ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => budget r b α ε p.1 p.2) := by
  unfold budget
  fun_prop

theorem matched (a : Matches U l p₀ w₀ w₁ w₂ D z) (y : 0 ≤ z) (k : 0 < ε) :
    ∀ᶠ j in U, 0 < w₀ j ∧ ∀ v : 0 < w₀ j, ∀ q : Fin d → ℝ, Probability q →
      dist (D j * ‖h.single q p₀ v‖^2) z < ε := by
  obtain ⟨E,B,f,g,w⟩ := ready h.scalar
  have m := budget_limit r z z z f g
  rw [show z^4-4*z^3*z+3*z^4=0 by ring,mul_zero] at m
  obtain ⟨n,⟨i,b,c⟩,t,u⟩ := (a.and_eventually
    (w.and (m.eventually (gt_mem_nhds (show 0 < ε^4 by positivity))))).exists
  have d₁ := cap_limit (A:=fun j => layout p₀ (w₀ j) (w₁ j) (w₂ j)) y (i.mono fun _ e => e.2.2) c
  have o := ((budget_continuous r z (E n) (B n)).tendsto (z,z)).comp (b.prodMk_nhds d₁)
  filter_upwards [i,o.eventually (gt_mem_nhds u)] with j a₁ a₂
  refine ⟨a₁.1,fun v q w => ?_⟩
  have t₁ := (power_four y (mul_nonneg a₁.2.2 (sq_nonneg _))).trans
    (control h w p₀ v t a₁.2.1 y a₁.2.2)
  rw [Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 4 k.le
  rw [Even.pow_abs (by decide : Even 4)]
  exact t₁.trans_lt a₂

#print axioms budget_continuous
#print axioms matched

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
