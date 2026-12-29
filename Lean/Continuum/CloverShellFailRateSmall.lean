import CloverShellFailRateRadius
/-! At a fixed parent the explicit front cost tends to zero uniformly over both depths beyond a single threshold. -/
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

lemma small_front (h : 2 ≤ l.val) (j : ℕ) (o : Mesh 1) (K : ℝ) (e : 0 < ε) :
    ∃ d : ℕ, ∀ b m : ℕ, d ≤ b → b ≤ m → ∀ q s, Refines l b o q → Refines l m o s →
      frontBill j K q s ≤ ε := by
  have h₁ : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val by omega)
  have u := tendsto_pow_atTop_atTop_of_one_lt h₁
  have a := tendsto_const_nhds (x:=o.a) |>.div_atTop u
  have y := a.const_mul ((j:ℝ)*|K|)
  have t := y.add (y.const_mul 8)
  rw [mul_zero,mul_zero,zero_add] at t
  obtain ⟨d,f⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds e))
  refine ⟨d,fun b m z g q s v w => ?_⟩
  have y : (j:ℝ)*K ≤ j*|K| := mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
  have x := f b z
  change (j:ℝ)*|K| * (o.a/l.val^b) + 8*((j:ℝ)*|K| * (o.a/l.val^b)) < ε at x
  rw [← v.spacing] at x
  exact (add_le_add (mul_le_mul y (v.finer w g) s.pos.le (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right y q.pos.le)
      (by norm_num : (0:ℝ) ≤ 8))).trans x.le

end MarkFlow

end YMCS.Marked.Shell
end
