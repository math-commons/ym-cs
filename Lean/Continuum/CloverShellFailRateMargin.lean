import CloverShellFailRateFirst
/-! For sufficiently small physical volume, the measured phase price leaves a uniform margin at every fixed power. -/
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

def Inside (p : Setup l τ k) (ρ : ℝ) (j : ℕ) (L : Period) :=
  15*p.transport * boxRatio L < earlyRate l ρ j

theorem Regime.margin {j : ℕ} (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (g : Inside p ρ j L) (d : ℕ) :
    ∀ᶠ i in G, Real.exp (logPrice (Q i) k - earlyRate l ρ j * beta 1 (Q i).a) ≤
      (Q i).a * (Q i).a^d := by
  obtain ⟨D,lo,hi⟩ := exists_between (show 15*p.transport * boxRatio L < earlyRate l ρ j from g)
  have h := polynomial_margin x (mul_pos (sub_pos.mpr hi) (show (0:ℝ) < 4 by norm_num)) 0 d
  filter_upwards [r.phase w x lo,h] with i a b
  have z : logPrice (Q i) k - earlyRate l ρ j * beta 1 (Q i).a ≤
      (d+1:ℕ) * Real.log (Q i).a := by
    calc
      _ ≤ 0 - (earlyRate l ρ j - D) * beta 1 (Q i).a := by linarith
      _ ≤ _ := by simpa only [beta,one_mul,mul_one,← mul_div_assoc] using b
  have y := Real.exp_le_exp.mpr z
  rw [← Real.log_pow,Real.exp_log (pow_pos (Q i).pos _),pow_succ,mul_comm ((Q i).a ^ d)] at y
  exact y

structure Eligible (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (n : ℕ) (F : ℝ)
    (q : Mesh 1) (J : Laws M) (A : Channel q.sides M) : Prop where
  temp : beta 1 q.a = F*(l.val:ℝ)^n
  suitable : Suitable p m₀ ρ F M
  linked : ∃ I, Route p n F (initLaw q k) I J A

end MarkFlow

end YMCS.Marked.Shell
end
