import SignedFiveTerminalTV
/-! Uniform control after changing the total mass of a complex vector to one. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

variable {u₁ u₂ : ι → ℂ} {D₀ : ℂ}

lemma outcome_mass (a : ∑ i, u₁ i = 1) (b : ∑ i, u₂ i = D₀)
    (e : ∑ i, ‖u₁ i-u₂ i‖ ≤ c) : ‖1-D₀‖ ≤ c := by
  rw [← a,← b,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans e

lemma outcome_norm (a : ∑ i, u₁ i = 1) (b : ∑ i, u₂ i = D₀)
    (e : ∑ i, ‖u₁ i-u₂ i‖ ≤ c) (h : c ≤ 1/2) (v : ∑ i, ‖u₁ i‖ ≤ 2) :
    ∑ i, ‖u₁ i - u₂ i/D₀‖ ≤ 6*c := by
  have g := outcome_mass a b e
  have t₀ := ratio_half (g.trans h)
  have p : 0 < ‖D₀‖ := by linarith
  have y := norm_pos_iff.mp p
  have f (i) : ‖u₁ i - u₂ i/D₀‖ ≤ (‖u₁ i-u₂ i‖+‖u₁ i‖*c)/‖D₀‖ := by
    conv_lhs => rw [← mul_div_cancel_right₀ (u₁ i) y,← sub_div,norm_div]
    refine div_le_div_of_nonneg_right ?_ p.le
    rw [show u₁ i*D₀-u₂ i = u₁ i-u₂ i-u₁ i*(1-D₀) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left g (norm_nonneg (u₁ i)))
  have c₀ := (norm_nonneg _).trans g
  refine (sum_le_sum (fun i _ => f i)).trans ?_
  rw [← sum_div,sum_add_distrib,← sum_mul,div_le_iff₀ p]
  nlinarith

end YMCS.Marked.Shell.LocalPhase
end
