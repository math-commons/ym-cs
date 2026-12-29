import CloverShellFailRatePayment
/-! Signed one-point subtraction on two changing meshes, uniformly over chosen depths and histories. -/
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

def diagonalResidual (p : Setup l τ k) (j : ℕ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ) :=
  residual p j q s A₁ A₂ J I ε (fun U => diagonalMark k q U - firstReal k q)
    (fun U => diagonalMark k s U - firstReal k q)

def DiagonalBound (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (j : ℕ) (q s : Mesh 1) :=
  ∀ {M : Shape} {A₁ : Channel q.sides M} {A₂ : Channel s.sides M} {J I : Laws M}
    {F ε : ℝ} {n m : ℕ}, Chosen p m₀ ρ n m F q s A₁ A₂ J I ε → 0 ≤ ε →
    |firstReal k s - firstReal k q| ≤ frontBill j 18 q s +
      diagonalResidual p j q s A₁ A₂ J I ε

theorem Regime.diagonal (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (y : Tendsto R₂ G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) (g : Inside p ρ j L) :
    ∀ᶠ i in G, DiagonalBound p m₀ ρ j (Q i) (R₂ i) := by
  filter_upwards [r.marks w x x (Eventually.of_forall fun _ => le_rfl) g one_pos,
    r.marks w x y e g one_pos] with i a b M A₁ A₂ J I F ε n m c h
  have t := c.payment h (diagonal_cont k _) (diagonal_cont k _) (diagonal_read k _) a.1 b.1
  rw [diagonal_read,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at t
  exact t

end MarkFlow

end YMCS.Marked.Shell
end
