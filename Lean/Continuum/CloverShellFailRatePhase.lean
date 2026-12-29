import CloverShellFailRateWindow
/-! An unconditional upper asymptotic on the phase price per unit incoming coupling. -/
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

def priceRatio (q : Mesh 1) (k : ℤ) := logPrice q k / beta 1 q.a

theorem SignedSlope.phase (s : SignedSlope k C) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (g : C * boxRatio L < D) :
    ∀ᶠ i in G, priceRatio (Q i) k ≤ D := by
  obtain ⟨a,u,h⟩ := floor_limit w x
  obtain ⟨B,_,t⟩ := s a u
  have r := ratio_limit x
  have b := large_beta ((spacing L).comp x)
  have v := ((r.const_mul B).div_atTop b).add (r.const_mul C)
  rw [zero_add] at v
  filter_upwards [b.eventually t,h,v.eventually (gt_mem_nhds g)] with i q m z
  have u := div_le_div_of_nonneg_right (q _ m) (beta_pos (Q i)).le
  rw [add_div,mul_div_cancel_right₀ _ (beta_pos (Q i)).ne'] at u
  exact u.trans z.le

lemma Regime.phase (s : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (g : 15*p.transport * boxRatio L < D) :
    ∀ᶠ i in G, logPrice (Q i) k ≤ D * beta 1 (Q i).a := by
  filter_upwards [s.slope.phase w x g] with i b
  exact (div_le_iff₀ (beta_pos _)).mp b
end MarkFlow

end YMCS.Marked.Shell
end
