import CloverShellInteriorLoss
/-! Convert a selectable power at the stopping scale to any prescribed microscopic power, including all inverse insertion factors. -/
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
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

lemma power_back (o : Mesh 1) (n : ℕ) :
    exp (-((n:ℝ)*log (beta 1 o.a))) ≤ o.a^n := by
  have h := beta_pos o
  rw [← log_pow,exp_neg,exp_log (pow_pos h n),← inv_pow]
  refine pow_le_pow_left₀ (inv_nonneg.mpr h.le) ?_ _
  rw [beta,mul_one,inv_div]
  linarith only [o.pos]

lemma power_sparse (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (C : ℝ) (j n : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ i in G, C * (exp (-(P*log (beta 1 (parentAt l θ (Q i)).a))) /
      (Q i).a^j) ≤ (Q i).a^n := by
  obtain ⟨b,h⟩ := radix_scale g a c (j+n)
  refine ⟨((b+1:ℕ):ℝ),by exact_mod_cast (show 1 ≤ b+1 by omega),?_⟩
  have t : Tendsto (fun i => exp (-(((b+1:ℕ):ℝ)*log (beta 1 (parentAt l θ (Q i)).a))) /
      (Q i).a^(j+n)) G (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i =>
      div_nonneg (exp_pos _).le (pow_pos (Q i).pos _).le) ?_ ((h L).rate.comp x)
    filter_upwards [parent_good g a c w x d] with i e
    apply div_le_div_of_nonneg_right _ (pow_pos (Q i).pos _).le
    rw [← parent_eq e]
    exact power_back _ _
  have z := t.const_mul C
  rw [mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with i y
  rw [pow_add,← div_div,← mul_div_assoc] at y
  exact ((div_le_iff₀ (pow_pos (Q i).pos n)).mp y.le).trans_eq (one_mul _)

end MarkFlow

end YMCS.Marked.Shell
end
