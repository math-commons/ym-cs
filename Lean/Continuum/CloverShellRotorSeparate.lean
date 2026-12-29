import CloverShellRotorDual
/-! Normalized mixing is invariant under multiplication by any common nonzero complex constant. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

open ProbabilityTheory
variable [IsProbabilityMeasure μ] {W₁ : (ι → E) → ℂ}

variable {J : Finset ι → (ι → E) → ℂ}

variable [Zero E] [Fintype ι] {v : ι → ℝ}

def Separates (μ : Measure (ι → E)) (w v : ι → ℝ) (W : (ι → E) → ℂ) :=
  ∀ {f g : (ι → E) → ℂ} {d b p q : ℝ}, Weighted μ univ w d f p → 0 ≤ d →
    Weighted μ univ v b g q → 0 ≤ b → ‖connected μ W f g‖ ≤ 2*p*q*d*b

omit [LinearOrder ι] [Fintype ι] [IsProbabilityMeasure μ] [Zero E] in
lemma read_scale {c : ℂ} (z : c ≠ 0) (a : H =ᵐ[μ] fun x => c * W x) (f : (ι → E) → ℂ) :
    readAt μ H f = readAt μ W f := by
  have e : Z μ H = c * Z μ W := (integral_congr_ae a).trans (integral_const_mul _ _)
  have v : (fun x => H x * f x) =ᵐ[μ] fun x => c * (W x * f x) := by
    filter_upwards [a] with x y
    rw [y,mul_assoc]
  rw [readAt,integral_congr_ae v,integral_const_mul,e,mul_div_mul_left _ _ z,readAt]

omit [IsProbabilityMeasure μ] [Zero E] in
lemma Separates.scale (h : Separates μ w v W) {c : ℂ} (z : c ≠ 0)
    (a : H =ᵐ[μ] fun x => c * W x) : Separates μ w v H := by
  intro f g d b p q u r t i
  simp only [connected,read_scale z a]
  exact h u r t i

end YMCS.Marked.Patch
end
