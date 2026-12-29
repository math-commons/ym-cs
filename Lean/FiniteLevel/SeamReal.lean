import PhysicalMoments
/-!
# A signed reflection bound retaining the diagonal real parts
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
abbrev Probe (N : Shape) := C(Torus.Field N,ℂ)
abbrev Test (N : Shape) := C(Torus.Field N,ℝ)
variable {Y : Probe N} {F G : Test N} {a r : ℝ}

lemma real_bound {μ : Measure (Torus.Field N)} {f g h : Torus.Field N → ℂ}
    (p : Integrable f μ) (q : Integrable g μ) (r : Integrable h μ)
    (v : ∀ z, 2 * ‖f z‖ ≤ (g z).re + (h z).re) :
    2 * ‖∫ z, f z ∂μ‖ ≤ (∫ z, g z ∂μ).re + (∫ z, h z ∂μ).re := by
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have e : Integrable (fun z => (g z).re) μ := q.re
  have u : Integrable (fun z => (h z).re) μ := r.re
  rw [← integral_const_mul]
  refine (integral_mono (p.norm.const_mul _) (e.add u) v).trans_eq ?_
  simp only [Pi.add_apply,integral_add e u]
  exact congrArg₂ (· + ·) (Complex.reCLM.integral_comp_comm q)
    (Complex.reCLM.integral_comp_comm r)

theorem strong (c : SiteCut.Cut N) (k : ℤ) {F A D : Torus.Field N → ℂ} (p : Continuous F) (q : Continuous A)
    (r : Continuous D)
    (h : ∀ B, ∃ (f g : Torus.Field N → ℂ) (a : ℂ) (b : ℝ), Continuous f ∧ Continuous g ∧
       ‖a‖ ≤ b ∧ (∀ U V, F (c.paste B U V) = a * (f U * conj (g V))) ∧
       (∀ U V, A (c.paste B U V) = b * (f U * conj (f V))) ∧
       (∀ U V, D (c.paste B U V) = b * (g U * conj (g V)))) :
    2 * ‖integralC k F‖ ≤ (integralC k A).re + (integralC k D).re := by
  rw [c.totalC k p,c.totalC k q,c.totalC k r]
  refine real_bound (c.condC_int k p) (c.condC_int k q)
    (c.condC_int k r) fun B => ?_
  obtain ⟨f,g,a,b,x,y,t,u,v,w⟩ := h B
  obtain ⟨e,_,_⟩ := c.complex_arithmetic B k x y
  rw [c.condC_eq k B u,c.condC_eq k B v,c.condC_eq k B w,
     norm_mul,
     Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,mul_left_comm]
  exact mul_le_mul t e (by positivity) ((norm_nonneg a).trans t)



#print axioms real_bound
#print axioms strong

end Seam

end YMCS.Marked.FiniteLevel.Flow
