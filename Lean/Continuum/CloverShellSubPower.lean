import CloverShellSubRows
/-! The power of a partial translation sum grows at most linearly with the number of sampled translations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

lemma window_power (g : 0 ≤ β) (c : Projects S β f h)
    (d : Few S D₀ (fun U => f U-h U)) (A : Finset (Site N)) :
    let r := fun U => f U-h U
    power β (windowSum A r) ≤ A.card * (D₀.card * power β r) := by
  intro r
  have b : Continuous r := c.src.sub c.dst
  rw [← square_power,← pairing,window_pair β A b (window_cont A b)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (D₀.card:ℝ)*power β r) fun i _ => ?_).trans_eq ?_)
  · rw [← pairing_star β (windowSum A r) (push i r),RCLike.norm_conj]
    exact window_row g c d A i
  rw [sum_const,nsmul_eq_mul]

end YMCS.Marked.Shell
end
