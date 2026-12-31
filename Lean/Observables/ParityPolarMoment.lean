import ParityReentryCenter
/-!
# Centered product formulas for polynomial averages
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
namespace Average
variable (μ : Average E) {f g h : E → ℝ}

def fluct (f : E → ℝ) (x : E) := f x - μ.eval f

theorem fluct_poly (p : Poly f) : Poly (μ.fluct f) := p.sub (.const _)

theorem fluct_zero (p : Poly f) : μ.eval (μ.fluct f) = 0 := by
  unfold fluct
  rw [μ.sub p (Poly.const _),μ.const,sub_self]

theorem cov_product (p : Poly f) (q : Poly g) :
    μ.cov f g = μ.eval (fun x => μ.fluct f x * μ.fluct g x) := by
  have k : μ.cov (μ.fluct f) (μ.fluct g) = μ.cov f g := by
    rw [show μ.cov (μ.fluct f) (μ.fluct g) = μ.cov f (μ.fluct g) from
      μ.cov_centered (μ.fluct_poly q) p _]
    exact μ.cov_center p q _
  rw [← k,cov,μ.fluct_zero p,zero_mul,sub_zero]

theorem third_product (a : Poly h) (p : Poly f) (q : Poly g) :
    μ.third h f g = μ.eval (fun x => μ.fluct h x * (μ.fluct f x * μ.fluct g x)) := by
  have k : μ.third (μ.fluct h) (μ.fluct f) (μ.fluct g) = μ.third h f g :=
    (μ.third_centered a (μ.fluct_poly p) (μ.fluct_poly q) _).trans
      (μ.third_center_marks a p q _ _)
  rw [← k,third,μ.fluct_zero p,μ.fluct_zero q,zero_mul,mul_zero,sub_zero,sub_zero,
    cov,μ.fluct_zero a,zero_mul,sub_zero]

#print axioms cov_product
#print axioms third_product
end Average
end YMCS.Curvature.Block.Matching
end
