import CloverShellOmit
/-! A label-uniform clover bound by its actual average plaquette losses, including the off-diagonal components. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)

lemma local_pair (P Q : SU) :
    |halfTrace P * halfTrace Q - halfTrace (P⁻¹ * Q)| ≤ loss P + loss Q := by
  have w := trace_pair P Q
  have x := (abs_le.mp (half_bounds (P*Q))).2
  have y := (abs_le.mp (half_bounds (P⁻¹*Q))).2
  have l := mul_nonneg (loss_range P).1 (loss_range Q).1
  unfold loss at l ⊢
  exact abs_le.mpr ⟨by linarith only [l,y],by linarith only [l,w,x]⟩

theorem average_le (A B : Corners → SU) :
    |component A B| ≤ plaquettes A + plaquettes B := by
  have v := Finset.abs_sum_le_sum_abs
    (fun u => ∑ t, (halfTrace (A u) * halfTrace (B t) - halfTrace ((A u)⁻¹*B t))) univ
  have u := v.trans (sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun t _ => local_pair (A z) (B t)))
  rw [joined,abs_mul] at u
  simp only [sum_add_distrib,sum_const,card_univ,Corners,Fintype.card_prod,Fintype.card_bool,
    nsmul_eq_mul,← mul_sum] at u
  unfold plaquettes
  norm_num at u
  linarith

lemma plaq_nn (A : Corners → SU) : 0 ≤ plaquettes A :=
  div_nonneg (sum_nonneg fun _ _ => (loss_range _).1) (by norm_num)

lemma plaq_le (A : Axis → Corners → SU) (i : Axis) :
    plaquettes (A i) ≤ ∑ j, plaquettes (A j) :=
  single_le_sum (f:=fun j => plaquettes (A j)) (fun _ _ => plaq_nn _) (mem_univ i)

end YMCS.Marked.Shell
end
