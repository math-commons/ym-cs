import CloverShellTailGates
/-! Weighted leakage bounds on all incoming, rejected and outgoing bad regions on one trajectory. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

theorem Route.debits (a : Route p n F W I J A)
    (r : Regime p m₀ ρ) (b : Funded p m₀ ρ F M) (g : Gate) :
    A.debit (Forest.rejectionRate l (slower l ρ)) W F
      (A.toll (Forest.rejectionRate l (slower l ρ)) p.r₀ g W F) := by
  induction a with
  | bare => rfl
  | next prev c hs e u ih =>
    rw [Channel.debit,prev.whole,Channel.toll]
    exact ⟨_,ih (b.back r),_,g.rare r b prev.forward c hs e u,rfl⟩

def Enclosed (p : Setup l τ k) (ρ F : ℝ) (W : Laws N) (A : Channel N M) :=
  (∀ g : Gate, A.toll (Forest.rejectionRate l ρ) p.r₀ g W F ≤
      allowance l ρ F * ‖W.trace‖) ∧
  eventCost (Forest.exterior M p.r₀) (A.send W.a) ≤ allowance l ρ F * ‖W.trace‖

lemma Fund.enclosed (h : Fund p (slower l ρ) F W J A) (a : Route p n F W I J A)
    (r : Regime p m₀ ρ) (b : Funded p m₀ ρ F M) :
    Enclosed p (slower l ρ) F W A := by
  refine ⟨fun g => h.all _ (a.debits r b g),?_⟩
  rw [show A.send W.a = J.a from a.fits.2.1]
  exact h.last

lemma attach_edges (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (t : beta 1 q.a = F*l.val^n) (b : Funded p m₀ ρ F M)
    (r : Regime p m₀ ρ) (h : FundPath p (slower l ρ) n F (Laws.start N β k) J) :
    ∃ C : Channel q.sides M, Eligible p m₀ ρ n F q J C ∧
      Enclosed p (slower l ρ) F (initLaw q k) C := by
  subst N β
  obtain ⟨I,C,z,g⟩ := h
  exact ⟨C,⟨t,b.2.2.1,I,z⟩,g.enclosed z r b⟩

end MarkFlow

end YMCS.Marked.Shell
end
