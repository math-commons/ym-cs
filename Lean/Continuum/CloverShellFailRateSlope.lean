import CloverShellFailRateGap
/-! Translate an incoming coupling margin to decay for both powers of the microscopic lattice spacing. -/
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

theorem slope_decay (x : Tendsto Q G (approach thermalNode L))
    {B δ : ℝ} (s : 0 < δ) (f : ∀ i, Comparison.Test (Q i).sides)
    (h : ∀ᶠ i in G, ∃ D : ℝ, (f i).rare (initLaw (Q i) k) (initLaw (Q i) k) D ∧
      logPrice (Q i) k - D ≤ B - δ * beta 1 (Q i).a) (d : ℕ) :
    Tendsto (fun i => scalarFailure (Q i) k (f i) d) G (𝓝 0) := by
  refine margin_limit x f ?_
  filter_upwards [h,polynomial_margin x (show 0 < δ*4 by positivity) B d] with i j u
  obtain ⟨D,r,b⟩ := j
  refine ⟨D,r,b.trans ?_⟩
  simpa only [beta,one_mul,mul_one,← mul_div_assoc] using u

def SignedSlope (k : ℤ) (C : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ F : ℝ in atTop, ∀ M, SideFloor a F M →
    Real.log ((Laws.start M F k).reference / ‖Z M F k‖) ≤
      B * (Forest.count M / F^3) + C * (Forest.count M / F^3) * F
end MarkFlow

end YMCS.Marked.Shell
end
