import CloverShellSine
/-! Summing the four leaf matrices exactly recovers the clover Gram matrix, with a sharp Jensen factor of four. -/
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

def totalSine (A : Corners → SU) := ∑ i, leafSine (A i)

lemma dot_sum (X Y : Corners → Torus.Block) :
    dot (∑ i, X i) (∑ j, Y j) = ∑ i, ∑ j, dot (X i) (Y j) := by
  simp only [dot,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum,
    sum_div]
  rw [Finset.sum_comm]

lemma dot_average (X : Corners → Torus.Block) :
    dot (∑ i, X i) (∑ i, X i) ≤ 4 * ∑ i, dot (X i) (X i) := by
  have b (i j : Corners) : dot (X i) (X j) ≤ (dot (X i) (X i) + dot (X j) (X j))/2 :=
    by linarith only [dot_square (X i) (X j) 1]
  rw [dot_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => b i j).trans ?_
  simp only [← sum_div,sum_add_distrib,sum_const,card_univ,Corners,
    Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,← mul_sum]
  norm_num

theorem total_pair (A B : Corners → SU) :
    dot (totalSine A) (totalSine B) = 16 * component A B := by
  have e (i j : Corners) : dot (leafSine (A i)) (leafSine (B j)) =
      -(halfTrace (A i) * halfTrace (B j) - halfTrace ((A i)⁻¹*B j)) := by rw [leaf_pair,neg_sub]
  simp only [totalSine,dot_sum,e,sum_neg_distrib,joined]
  ring

lemma total_bound (A : Corners → SU) :
    dot (totalSine A) (totalSine A) ≤ 32 * plaquettes A := by
  refine (dot_average (fun i => leafSine (A i))).trans ?_
  have h := sum_le_sum (s:=univ) fun i _ => leaf_bound (A i)
  rw [← mul_sum] at h
  unfold plaquettes
  linarith

end YMCS.Marked.Shell
end
