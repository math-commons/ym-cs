import CloverShellFailRateQuote
/-! A single traced choice supplies the bare phase price, all positive forward estimates and the uniform signed depth comparison. -/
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

structure Regime (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) : Prop where
  base : 32 ≤ l.val
  heat : 0 < τ
  saving : 0 < ρ
  range : RateRange p m₀ ρ
  slope : SignedSlope k (15*p.transport)

theorem from_tracing {H : ℕ} (hl : 32 ≤ l.val) (ht : 0 < τ) (a : Tracing p γ D E H) :
    ∃ m₀ ρ, Regime p m₀ ρ := by
  obtain ⟨_,_,b⟩ := a.budget
  have y := trial_equips a.ready
  let r : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨s,h,u,_⟩ := y.calibrate (m:=r) hl ht b (by simp [r]) (by simp [r])
  exact ⟨r,s,hl,ht,h,u,slope_of_equipped hl ht b y⟩

theorem signed_regime (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (E : ℝ) (H : ℕ) (m₀ : ℕ+) (ρ : ℝ),
        Tracing r.setup r.γ r.D E H ∧ SignedTest r.setup r.γ r.D E H ∧ Regime r.setup m₀ ρ := by
  obtain ⟨L,u⟩ := Descent.signed_depth_cap ht
  refine ⟨L,fun l o h v k => ?_⟩
  obtain ⟨r,E,H,x,y,_⟩ := u l o h v k
  obtain ⟨m₀,ρ,b⟩ := from_tracing h ht x
  exact ⟨r,E,H,m₀,ρ,x,y,b⟩
end MarkFlow

end YMCS.Marked.Shell
end
