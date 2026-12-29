import TorusMarkTrace
/-! Apply translation invariance and sum the signed means, with no sign assumption on the correction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

lemma mean_sum {ι : Type} [Fintype ι] (f : ι → Field N → ℂ)
    (c : ∀ i, Continuous (f i)) (β : ℝ) (k : ℤ) :
    expectation β k (fun U => ∑ i, f i U) = ∑ i, expectation β k (f i) := by
  have b (i : ι) (_ : i ∈ univ) : Integrable (fun U => density β k U * f i U) (prior N) :=
    ((density_continuous _ _).mul (c i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [expectation,Finset.mul_sum]
  rw [integral_finsetSum _ b,sum_div]

def diagSum (N : Shape) (k : ℤ) (β : ℝ) :=
  ∑ i : Axis, target β k (diag i) (0 : Site N)

lemma mean_sum_Y (N : Shape) (k : ℤ) (β : ℝ) :
    expectation β k (fun U : Field N => ∑ x, ∑ i : Axis, Y β U x (diag i)) =
      (Fintype.card (Site N):ℂ) * diagSum N k β := by
  have e (x : Site N) :
      expectation β k (fun U => ∑ i, Y β U x (diag i)) = diagSum N k β := by
    rw [mean_sum (fun i U => Y β U x (diag i)) (fun i => Y_continuous _ _ _)]
    exact sum_congr rfl fun i _ => target_const _ _ _ _ _
  rw [mean_sum (fun x U => ∑ i, Y β U x (diag i))
    (fun x => continuous_finsetSum _ fun i _ => Y_continuous _ _ _)]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

end YMCS.Marked.Stencil
end
