import CloverResponseLinear
/-! A common field and one independent copy per slot remove all centering constants under the integral. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def cloud (β : ℝ) (k : ℤ) (F : Fin n → Field N → ℂ) (U : Field N) :=
  (∫ V : Fin n → Field N,
    ∏ i, density β k (V i) * (F i U - F i (V i))
    ∂(Measure.pi (fun _ : Fin n => prior N))) / (Z N β k)^n

theorem cloud_eq (z : Z N β k ≠ 0) (F : Fin n → Field N → ℂ)
    (c : ∀ i, Continuous (F i)) (U : Field N) :
    cloud β k F U = ∏ i, (F i U - expectation β k (F i)) := by
  have h (i : Fin n) :
      (∫ V, density β k V * (F i U - F i V) ∂prior N) =
        (F i U - expectation β k (F i)) * Z N β k := by
    apply (div_eq_iff z).mp
    change expectation β k (fun V => F i U - F i V) = _
    rw [avg_sub continuous_const (c i),avg_const z]
  unfold cloud
  rw [integral_fintype_prod_eq_prod (fun i V => density β k V * (F i U - F i V))]
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_div_cancel_right₀ _ (pow_ne_zero _ z)]

def marks (β : ℝ) (p : Fin n → Label) (x : Fin n → Site N) (i : Fin n) (U : Field N) :=
  Y β U (x i) (p i)

theorem cloud_moment (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    localRead k p o =
      expectation (beta 1 o.grid.a) k (cloud (beta 1 o.grid.a) k
        (marks (beta 1 o.grid.a) p o.node)) / (o.grid.a:ℂ)^(3*n) := by
  have e : cloud (beta 1 o.grid.a) k (marks (beta 1 o.grid.a) p o.node) =
      fun U => ∏ i, (Y (beta 1 o.grid.a) U (o.node i) (p i) -
        target (beta 1 o.grid.a) k (p i) (o.node i)) := by
    funext U
    exact cloud_eq (grid_nz k o.grid) _ (fun i => Y_continuous _ _ _) U
  rw [e,← avg_div,localRead,prodMean]
  simp only [localQ,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]

end YMCS.Marked.Replicas
end
