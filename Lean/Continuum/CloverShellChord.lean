import CloverShellGram
/-! Contractive estimate from paired leaf holonomies to the transported sine sum. -/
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
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H I J' : Torus.Block}

def chord (A B : Corners → SU) := (∑ i, loss ((A i)⁻¹ * B i)) / 4

lemma chord_nn (A B : Corners → SU) : 0 ≤ chord A B :=
  div_nonneg (sum_nonneg fun _ _ => (loss_range _).1) (by norm_num)

theorem total_difference (A B : Corners → SU) :
    dot (totalSine A - totalSine B) (totalSine A - totalSine B) ≤ 32 * chord A B := by
  rw [totalSine,totalSine,← sum_sub_distrib]
  refine (dot_average _).trans ?_
  have h := sum_le_sum (s:=univ) fun i _ => leaf_increment (A i) (B i)
  rw [← mul_sum] at h
  unfold chord
  linarith

lemma component_left (A B D : Corners → SU) :
    |component A D - component B D| ≤ 2 * Real.sqrt (chord A B * plaquettes D) := by
  have h := (dot_schwarz (totalSine A - totalSine B) (totalSine D)).trans
    (mul_le_mul (total_difference A B) (total_bound D) (dot_nn _) (by
      have := chord_nn A B
      positivity))
  rw [sq_abs,dot_sub,total_pair,total_pair] at h
  have t : |component A D - component B D| / 2 ≤ Real.sqrt (chord A B * plaquettes D) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,sq_abs]
    linarith
  linarith

lemma component_flip (A B : Corners → SU) : component A B = component B A := by
  have q := dot_swap (totalSine A) (totalSine B)
  rw [total_pair,total_pair] at q
  linarith

theorem component_change (A B D E : Corners → SU) :
    |component A B - component D E| ≤
      2 * Real.sqrt (chord A D * plaquettes B) +
      2 * Real.sqrt (chord B E * plaquettes D) := by
  refine (abs_sub_le _ (component D B) _).trans (add_le_add (component_left _ _ _) ?_)
  rw [component_flip D B,component_flip D E]
  exact component_left _ _ _

end YMCS.Marked.Shell
end
