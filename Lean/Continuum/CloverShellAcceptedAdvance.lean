import CloverShellAcceptedSeries
/-! The same transition pays for the actual rejection cost and for all earlier cut costs, each with its original exponential weight. -/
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

open Real

def Budgeted (p : Setup l τ k) (u : Comparison.Budget)
    (n : ℕ) (F : ℝ) (W : Laws N) (I J : Laws M) :=
  ∃ A : Channel N M, Route p n F W I J A ∧
    A.charged u.d W F ≤ W.scale J * exp (u.cap F)

lemma Budgeted.carry {I J : Laws (Torus.Cells.fine l M)} {s : ℝ}
    (a : Budgeted p u₀ n (l.val*B) W I J)
    (v : Comparison.Grid u₀ W I J (l.val*B))
    (c : Cut l M) (h : 0 ≤ s) (eq : s = B/τ) (pass : Forest.Forward c p.r₀ p.r₀)
    (high : u₀.large B) (g : (1+u₀.a)*B ≤ l.val*B) (hl : 4 ≤ l.val)
    (f : u₀.η = u₀.d/4)
    (inc : |log (W.scale J) - log (W.scale (J.out c h))| ≤ u₀.charge B)
    (z : Checks W I J (c.fail h) (u₀.K + u₀.L*u₀.v*(l.val*B)) (u₀.d*(l.val*B))) :
    Budgeted p u₀ (n+1) B W (I.out (Cut.whole l M) h) (J.out c h) := by
  obtain ⟨A,r,a⟩ := a
  refine ⟨_,.next r c h eq pass,?_⟩
  rw [Channel.charged,show A.send W.a = J.a from r.fits.2.1]
  have four : 4*B ≤ (l.val:ℝ)*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl) high.1.le
  exact weighted_advance u₀ (Laws.scale_pos v.positive _) (Laws.scale_pos v.positive _)
    high g four f inc a (z.pay v.good v.positive v.physical.run v.large.1)

end MarkFlow

end YMCS.Marked.Shell
end
