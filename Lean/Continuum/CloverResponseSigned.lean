import CloverResponseWilson
/-! Exact single-region replacement. The signed correction uses the local variation of the true determinant. -/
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

def defect (S : Set (Site N)) (β : ℝ) (k : ℤ) (f : Field N → ℂ) (U : Field N) :=
  patch S (fun V => density β k V * f V) U -
    patch S (density β k) U * relax S β f U

lemma defect_zero (S : Set (Site N)) (β : ℝ) (f : Field N → ℂ) (U : Field N) :
    defect S β 0 f U = 0 := by
  rw [defect,relax,mul_div_cancel₀ _ (denominator S β U),sub_self]

def debit (S : Set (Site N)) (β : ℝ) (k : ℤ) (f h : Field N → ℂ) :=
  (∫ U, defect S β k f U * h U ∂prior N) / Z N β k

theorem swap_cost (S : Set (Site N)) (β : ℝ) (k : ℤ) (b : Continuous f)
    (c : Continuous h) (e : Detached S h) :
    expectation β k (fun U => f U * h U) -
      expectation β k (fun U => relax S β f U * h U) = debit S β k f h := by
  let D := density (N:=N) β k
  have x : Continuous (fun U => D U * (f U*h U)) :=
    (density_continuous _ _).mul (b.mul c)
  have y : Continuous (fun U => D U * (relax S β f U*h U)) :=
    (density_continuous _ _).mul ((relax_cont S β b).mul c)
  rw [expectation,expectation,← sub_div,← integral_sub (cont_int x) (cont_int y)]
  rw [patch_integral S (f:=fun U => D U*(f U*h U) - D U*(relax S β f U*h U)) (x.sub y)]
  unfold debit
  congr 1
  refine integral_congr_ae (.of_forall fun U => ?_)
  have t : Continuous (refresh S U) :=
    (refresh_cont S).comp (continuous_const.prodMk continuous_id)
  dsimp only
  unfold patch
  refine (integral_sub (cont_int (x.comp t)) (cont_int (y.comp t))).trans ?_
  simp only [Function.comp_apply,e U _,relax_fixed S β f U _,← mul_assoc,integral_mul_const,
    defect,patch,sub_mul,D]

end YMCS.Marked.Replicas
end
