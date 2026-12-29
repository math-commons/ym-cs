import CloverShellRotorMark
/-! The two weighted estimates pass through almost everywhere equality in the signed response. -/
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

omit [IsProbabilityMeasure μ] [Zero E] [LinearOrder ι] [Fintype ι] in
lemma read_eq (h : f =ᵐ[μ] g) (W : (ι → E) → ℂ) :
    readAt μ W f = readAt μ W g := by
  unfold readAt
  congr 1
  apply integral_congr_ae
  exact (EventuallyEq.refl _ W).mul h

omit [IsProbabilityMeasure μ] [Zero E] in
lemma Separates.cov (h : Separates μ w v W) (u : LocPrice μ univ w d f p) (a : 0 ≤ d)
    (t : LocPrice μ univ v b g q) (r : 0 ≤ b) :
    ‖connected μ W f g‖ ≤ 2*p*q*d*b := by
  obtain ⟨F,i,e⟩ := u
  obtain ⟨G,j,y⟩ := t
  rw [connected,read_eq e,read_eq y,read_eq (e.mul y)]
  exact h i a j r

end YMCS.Marked.Patch
end
