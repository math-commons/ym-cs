import SignedFiveUncharged
/-! Compute the exact scalar introduced on the uncharged sites. -/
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


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

lemma temporary_prod (a : q.a ≤ 1) (j w : ℕ) (S R : Finset (Site N))
    (u : Site N → Probe) (U : Field N) :
    siteProd R (temporary a j w S u) U = ((q.a^(j+2))^w)^(R \ S).card * siteProd R u U := by
  let c := (q.a^(j+2))^w
  have b : (R \ S) = R.filter (fun x => x ∉ S) := by ext x; simp
  rw [b,← prod_const,prod_filter,siteProd,siteProd,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i ∈ S <;> simp [temporary,lowerProbe,e]

lemma temporary_read (a : q.a ≤ 1) (j w : ℕ) (S R : Finset (Site N))
    (u : Site N → Probe) (β : ℝ) (k : ℤ) :
    ‖Torus.expectation β k (fun U => (siteProd R (temporary a j w S u) U:ℂ))‖ =
      ((q.a^(j+2))^w)^(R \ S).card * ‖Torus.expectation β k (fun U => (siteProd R u U:ℂ))‖ := by
  have v := q.pos
  simp only [Torus.expectation,temporary_prod,Complex.ofReal_mul,
    mul_left_comm (density β k _),integral_const_mul,mul_div_assoc,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ ((q.a^(j+2))^w)^(R \ S).card by positivity)]

end YMCS.Marked.Shell.LocalPhase
end
