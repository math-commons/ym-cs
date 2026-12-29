import CloverShellFailRateReplace
/-! Take out an explicitly vanishing term at both spacings after shifting by the exact old signed expectation. -/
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

def frontBill (j : ℕ) (K : ℝ) (q s : Mesh 1) := j*K*s.a + 8*(j*K*q.a)

lemma front_limit (x : Tendsto Q G (approach thermalNode L))
    (y : Tendsto R₂ G (approach thermalNode L)) (j : ℕ) (K : ℝ) :
    Tendsto (fun i => frontBill j K (Q i) (R₂ i)) G (𝓝 0) := by
  have u := ((spacing L).comp y).const_mul ((j:ℝ)*K)
  have v := (((spacing L).comp x).const_mul ((j:ℝ)*K)).const_mul 8
  have g := u.add v
  rw [mul_zero,mul_zero,zero_add] at g
  exact g

theorem Chosen.payment (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε) (e : 0 ≤ ε)
    (h : Continuous T₁) (v : Continuous T₂)
    {z : ℂ} (y : expectation (beta 1 q.a) k T₁ = z)
    (u : FrontBound p m₀ ρ j q (fun U => T₁ U - z) K)
    (w : FrontBound p m₀ ρ j s (fun U => T₂ U - z) K) :
    ‖expectation (beta 1 s.a) k T₂ - z‖ ≤ frontBill j K q s +
      residual p j q s A₁ A₂ J I ε (fun U => T₁ U - z) (fun U => T₂ U - z) := by
  have t := cross_depth c.old c.fresh c.compare h v (grid_nz k q) (grid_nz k s)
  unfold deepPrice at t
  rw [y] at t
  exact (t.trans (c.replace e j _ _)).trans (add_le_add
    (add_le_add (w c.second) (mul_le_mul_of_nonneg_left (u c.first) (by norm_num))) le_rfl)

end MarkFlow

end YMCS.Marked.Shell
end
