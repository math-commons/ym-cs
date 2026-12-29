import CloverShellAcceptedParent
/-! Existence of eligible forward routes on every sufficiently fine parent, including large physical volumes and all refinement depths. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

lemma install_route (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (t : beta 1 q.a = F*l.val^n) (b : Suitable p m₀ ρ F M)
    (h : ∃ I, Forest.ForwardHistory l τ p.r₀ p.r₀ k n F (Laws.start N β k) I J) :
    ∃ A : Channel q.sides M, Eligible p m₀ ρ n F q J A := by
  subst N β
  obtain ⟨I,x⟩ := h
  obtain ⟨A,z⟩ := lift_history (p:=p) x
  exact ⟨A,t,b,I,z⟩

lemma Funded.install {o : Mesh 1} (a : Funded p m₀ ρ (beta 1 o.a) o.sides)
    (r : Regime p m₀ ρ) (tr : Tracing p γ D P H₀) (g : Refines l n o q) :
    ∃ (J : Laws o.sides) (A : Channel q.sides o.sides),
      ReadAt p γ D o.sides (beta 1 o.a) n J ∧
      Eligible p m₀ ρ n (beta 1 o.a) q J A ∧ Imposed p ρ (beta 1 o.a) q A := by
  obtain ⟨J,_,j,c⟩ := guided_produce tr.ready a.2.1 n o.sides r.heat a.1
  obtain ⟨A,h⟩ := install_route q g.sides g.temp g.temp a.2.2.1 c
  exact ⟨J,A,j.read,h,a.eligible r h⟩

end MarkFlow

end YMCS.Marked.Shell
end
