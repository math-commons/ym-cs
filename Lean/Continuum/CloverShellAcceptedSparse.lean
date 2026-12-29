import CloverShellAcceptedCutoff
/-! Every power of the original spacing is absorbed by the exponential saving on the output mesh, even at a growing blocking depth. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}

theorem sparse_decay (g : 1 < l.val) (r : 0 < ρ) (a : 0 ≤ θ) (c : θ < 1)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (j : ℕ) :
    Tendsto (fun i => Real.exp (-(Forest.rejectionRate l ρ *
      beta 1 (parentAt l θ (Q i)).a)) / (Q i).a^j) G (𝓝 0) := by
  obtain ⟨b,h⟩ := radix_scale g a c j
  have y := parent_limit g a c w x d
  have z : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  have u := polynomial_margin y (mul_pos z (by norm_num : (0:ℝ) < 4)) 0 b
  refine squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (Real.exp_pos _).le (pow_pos (Q i).pos _).le) ?_ ((h L).rate.comp x)
  filter_upwards [u,parent_good g a c w x d] with i f t
  apply div_le_div_of_nonneg_right _ (pow_pos (Q i).pos _).le
  have e := Real.exp_le_exp.mpr f
  rw [← Real.log_pow,Real.exp_log (pow_pos (parentAt l θ (Q i)).pos _)] at e
  rw [← parent_eq t]
  simpa only [beta,mul_one,← mul_div_assoc,zero_sub] using e

end MarkFlow

end YMCS.Marked.Shell
end
