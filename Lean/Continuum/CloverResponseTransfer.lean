import CloverResponseDebit
import CloverResponseCriterion
/-! Transfer exterior convergence to signed products when each local determinant error vanishes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def budget (S : Set (Site N)) (β : ℝ) (k : ℤ) (f h : Field N → ℂ) :=
  (‖Z N β 0‖ / ‖Z N β k‖)^2 *
    (power β (fun U => determinant k U - relax S β (determinant k) U) *
      power β (fluct S β f h))

def slotBudget (δ : ℝ) (k : ℤ) (p : Fin n → Label) (i : Fin n) (o : Observation 1 n) :=
  budget (rooms δ o i) (beta 1 o.grid.a) k (probes k p o i)
    (others (rooms δ o) (probes k p o) (beta 1 o.grid.a) i)

theorem error_zero (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ)
    (k : ℤ) (p : Fin n → Label)
    (q : ∀ i, Tendsto (slotBudget δ k p i) (approach fieldNode X) (𝓝 0)) :
    Tendsto (totalDebit δ k p) (approach fieldNode X) (𝓝 0) := by
  let c (i : Fin n) (o : Observation 1 n) :=
    debit (rooms δ o i) (beta 1 o.grid.a) k (probes k p o i)
      (others (rooms δ o) (probes k p o) (beta 1 o.grid.a) i)
  have t (i : Fin n) : Tendsto (c i) (approach fieldNode X) (𝓝 0) := by
    have y := (q i).sqrt
    rw [Real.sqrt_zero] at y
    refine squeeze_zero_norm' ?_ y
    filter_upwards [moving_islands h b v] with o g
    exact Real.le_sqrt_of_sq_le (local_estimate (beta_pos o.grid).le k ((g k p).cont i)
      (others_cont (g k p) _ i) (others_away (g k p) _ i))
  have e := tendsto_finsetSum univ (fun i _ => t i)
  rw [sum_const_zero] at e
  exact e

theorem transfer (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ)
    (k : ℤ) (p : Fin n → Label) {z : ℂ}
    (q : ∀ i, Tendsto (slotBudget δ k p i) (approach fieldNode X) (𝓝 0))
    (w : Tendsto (exteriorRead δ k p) (approach fieldNode X) (𝓝 z)) :
    Tendsto (localRead k p) (approach fieldNode X) (𝓝 z) := by
  have t := w.add (error_zero h b v k p q)
  rw [add_zero] at t
  exact t.congr' ((scoped_read h b v).mono fun _ e => (e k p).symm)

end YMCS.Marked.Replicas
end
