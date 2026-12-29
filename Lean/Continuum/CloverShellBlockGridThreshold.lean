import CloverShellBlockGridRare
/-! A logarithmic margin over the signed reference price gives a linear error after division by every required physical power. -/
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

lemma margin {f : Comparison.Test q.sides} {d : ℕ}
    (a : f.rare (initLaw q k) (initLaw q k) D)
    (h : logPrice q k - D ≤ (d+1:ℕ) * Real.log q.a) :
    scalarFailure q k f d ≤ q.a := by
  refine (rare_scale a d).trans ((div_le_iff₀ (pow_pos q.pos _)).mpr ?_)
  have e := Real.exp_le_exp.mpr h
  rw [← Real.log_pow,Real.exp_log (pow_pos q.pos _),pow_succ,mul_comm] at e
  exact e

theorem margin_limit (x : Tendsto Q G (approach thermalNode L))
    (f : ∀ i, Comparison.Test (Q i).sides) {d : ℕ}
    (h : ∀ᶠ i in G, ∃ D : ℝ, (f i).rare (initLaw (Q i) k) (initLaw (Q i) k) D ∧
      logPrice (Q i) k - D ≤ (d+1:ℕ) * Real.log (Q i).a) :
    Tendsto (fun i => scalarFailure (Q i) k (f i) d) G (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ ((spacing L).comp x)
  · exact div_nonneg (integral_nonneg fun U => mul_nonneg (norm_nonneg _) ((f i).lo U))
      (mul_nonneg (pow_nonneg (Q i).pos.le _) (norm_nonneg _))
  filter_upwards [h] with i b
  obtain ⟨_,r,m⟩ := b
  exact margin r m
end MarkFlow

end YMCS.Marked.Shell
end
