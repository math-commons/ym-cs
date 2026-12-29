import CloverShellBlockGridThreshold
/-! Any strict saving in inverse spacing absorbs the logarithmic margin for every fixed number of marks. -/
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

theorem polynomial_margin (x : Tendsto Q G (approach thermalNode L))
    {δ : ℝ} (s : 0 < δ) (B : ℝ) (d : ℕ) :
    ∀ᶠ i in G, B - δ / (Q i).a ≤ (d+1:ℕ) * Real.log (Q i).a := by
  have y : Tendsto (fun i => (Q i).a) G (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(spacing L).comp x,Eventually.of_forall fun i => (Q i).pos⟩
  have z : Tendsto (fun i => Real.log (Q i).a * (Q i).a) G (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp y
  have v := (((spacing L).comp x).const_mul B).sub (z.const_mul ((d+1:ℕ):ℝ))
  rw [mul_zero,mul_zero,sub_zero] at v
  filter_upwards [v.eventually (gt_mem_nhds s)] with i h
  rw [sub_le_comm,le_div_iff₀ (Q i).pos,sub_mul,mul_assoc]
  exact h.le
end MarkFlow

end YMCS.Marked.Shell
end
