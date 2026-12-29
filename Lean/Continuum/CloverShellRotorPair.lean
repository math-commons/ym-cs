import CloverShellRotorMix
/-! Exchange the two observables in the unnormalized centered integral without conjugation. -/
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

variable [Fintype ι]

omit [IsProbabilityMeasure μ] in
lemma Price.localAll (h : Price μ A f p) : Local univ p f :=
  ⟨h.nn,h.meas,h.bound,fun _ _ e => congrArg f (funext fun i => e i (mem_univ _))⟩

omit [LinearOrder ι] [IsProbabilityMeasure μ] [Fintype ι] in
lemma bias_pair (a : Integrable W μ) (t : Local T q g) (u : Local S p f) :
    (∫ x, bias μ W g x * f x ∂μ) =
    (∫ x, W x * g x * f x ∂μ) - (∫ x, W x * f x ∂μ) * readAt μ W g := by
  have e : (fun x => bias μ W g x * f x) =
      fun x => (W*g*f) x - (W*f) x * readAt μ W g := by
    funext x
    simp only [Pi.mul_apply,bias]
    ring
  rw [e,integral_sub (integrable_right (integrable_right a t.meas t.bound) u.meas u.bound)
    ((integrable_right a u.meas u.bound).mul_const _),integral_mul_const]
  rfl

omit [LinearOrder ι] [IsProbabilityMeasure μ] [Fintype ι] in
lemma bias_exchange (a : Integrable W μ) (t : Local T q g) (u : Local S p f) :
    (∫ x, bias μ W g x * f x ∂μ) = ∫ x, bias μ W f x * g x ∂μ := by
  rw [bias_pair a t u,bias_pair a u t]
  simp only [mul_right_comm (W _) (g _) (f _),readAt]
  ring

def connected (μ : Measure (ι → E)) (W g f : (ι → E) → ℂ) :=
  readAt μ W (g*f) - readAt μ W g * readAt μ W f

omit [LinearOrder ι] [IsProbabilityMeasure μ] [Fintype ι] in
lemma connected_eq (a : Integrable W μ) (t : Local T q g) (u : Local S p f) :
    connected μ W g f = (∫ x, bias μ W g x * f x ∂μ) / Z μ W := by
  rw [bias_pair a t u]
  simp only [connected,readAt,Pi.mul_apply,← mul_assoc]
  ring

end YMCS.Marked.Patch
end
