import SignedFiveCentered
/-! Identify the centered arrays with the physical clovers before the powers of spacing. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def basis (N : Shape) (β : ℝ) (p : Fin n → Label) :=
  fun j U => palm N β (p j) U / (β:ℂ)

def fieldAt (x : Fin n → Site N) (β : ℝ) (p : Fin n → Label) (j : Fin n) (U : Field N) :=
  Y β U (x j) (p j)

lemma at_mark (x : Fin n → Site N) (β : ℝ) (p : Fin n → Label) (j : Fin n) (U : Field N) :
    basis N β p j (slide (x j-pivot N) U) = fieldAt x β p j U / (β:ℂ) := by
  have e : addr (x j-pivot N) (pivot N) = x j := by
    change pivot N + (x j-pivot N) = x j
    abel
  rw [basis,palm,Y_slide,e]
  rfl

lemma at_one (x : Fin n → Site N) (β : ℝ) (p : Fin n → Label) (j : Fin n) :
    marginal x (basis N β p) j = fun U => fieldAt x β p j U / (β:ℂ) :=
  funext (at_mark x β p j)

lemma law_div (x : Fin n → Site N) (β : ℝ) (k : ℤ) (v : ℝ) (F : Field N → ℂ) (z : ℂ) :
    law β k x v (fun U => F U / z) = law β k x v F / z := by
  have h : (allowed x v).indicator (fun U => F U / z) =
      fun U => (allowed x v).indicator F U / z := by
    funext U
    by_cases e : U ∈ allowed x v <;> simp [e]
  rw [law,h,expect_div,law,div_right_comm]

def markScale (C β : ℝ) := β*(C+2)

lemma scaled_array (x : Fin n → Site N) (β C : ℝ) (p : Fin n → Label) (z : Fin n → ℂ) :
    scatter x (rebase C (basis N β p) (fun j => z j / (β:ℂ))) =
      fun U => shifted β p x z U / (markScale C β : ℂ)^n := by
  funext U
  simp only [scatter,rebase,offCenter,at_mark,fieldAt,← sub_div,div_div,
    shifted,markScale,Complex.ofReal_mul]
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

end YMCS.Marked.Shell.LocalPhase
end
