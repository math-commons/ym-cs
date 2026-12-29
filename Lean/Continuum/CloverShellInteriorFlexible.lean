import CloverShellInteriorRemap
/-! At every depth, test every threshold with one comparison constant and the original fixed survival rate. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

def FaceRange (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) :=
  ∃ A : ℝ, ∀ᶠ B : ℝ in atTop, ∀ η δ : ℝ, 0 < η → η ≤ ρ →
    32*η ≤ p.t₀ * δ → A + 11*Real.log B ≤ η*B →
    ∀ {n : ℕ} {N M : Shape} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n B W I J → Forest.Tall (2*m₀.val) M →
        Forest.Faces W I δ (η*B)

theorem flexible_from (hl : 32 ≤ l.val) (ht : 0 < τ) (a : Tracing p γ D P₀ H₀) :
    ∃ m₀ ρ, Regime p m₀ ρ ∧ FaceRange p m₀ ρ := by
  obtain ⟨cost,μ₁,b⟩ := a.budget
  have y := trial_equips a.ready
  let r : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨s,h,u,_⟩ := y.calibrate (m:=r) hl ht b (by simp [r]) (by simp [r])
  refine ⟨r,s,⟨hl,ht,h,u,slope_of_equipped hl ht b y⟩,?_⟩
  obtain ⟨d,pr⟩ := Forest.prices p.low
  refine ⟨Forest.padding (Forest.count (doubled r)) p.C d (4*Forest.coverReserve cost μ₁ 4 * Forest.count (halved r)),?_⟩
  filter_upwards [u.1,eventually_ge_atTop p.B,eventually_ge_atTop (1:ℝ)] with B x w g
  intro η δ hp le e o n N M W I J v t
  obtain ⟨z₁,c₁⟩ := actual_centers p y b (by omega) ht r (by simp [r]) (by simp [r]) B w n
  exact z₁.remap (by omega) (by simp [r]) (zero_le_one.trans g) c₁ (x n) pr le
    (Forest.round_paid (Forest.count_ge _) g hp e o) v t

theorem flexible_recipe (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (E : ℝ) (H : ℕ) (m₀ : ℕ+) (ρ : ℝ),
        Tracing r.setup r.γ r.D E H ∧ SignedTest r.setup r.γ r.D E H ∧
        Regime r.setup m₀ ρ ∧ FaceRange r.setup m₀ ρ := by
  obtain ⟨L,u⟩ := Descent.signed_depth_cap ht
  refine ⟨L,fun l o h v k => ?_⟩
  obtain ⟨r,E,H,x,y,_⟩ := u l o h v k
  obtain ⟨m₀,ρ,b,c⟩ := flexible_from h ht x
  exact ⟨r,E,H,m₀,ρ,x,y,b,c⟩

end MarkFlow

end YMCS.Marked.Shell
end
