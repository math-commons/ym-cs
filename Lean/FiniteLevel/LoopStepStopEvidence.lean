import LoopStepStopCompact
import RadiusScheme
/-!
# Retaining the analytic source and both deterministic tests at fixed terminal count
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Stop
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.Descent
open ScoreRows.Propagation.Assembly.Moving.Sequence (Level)
open Forest.Fold (roomier)
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k} {γ K : ℝ}

def Evidence (p : Setup l τ k) (γ K : ℝ) (n : ℕ) (z : ℕ → Level) :=
  p.dataAt γ K n z ∧
  HistoryTests p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.d p.ε τ p.L p.T k
    n z p.m p.r₀ p.C p.c₀ p.t₀

theorem retain (e : Equipped p γ K) : Along p (Evidence p γ K) := by
  intro n M β b
  obtain ⟨z,W,y,h,a,x,u,v⟩ := e n M β b
  exact ⟨z,W,y,h,a,x,⟨u,v⟩,v⟩

theorem fixed_small (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
        ∃ (p : Setup l τ k) (γ K : ℝ) (m : ℕ), P₀ p.s₂.r p.t ∧ Inner p m ∧
          ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
            Forest.count M ≤ P*(j:ℝ)^3 → FixedAlong p (Evidence p γ K) M := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k P₀ c₀
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := iteration_small P₀ c₀ (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,ok,w,ready⟩ := setup_small trial
  obtain ⟨p,m,f,b,_,bound₀,r₀⟩ := inner_small ok w gate ready
  have r := trial_equips r₀
  let m₀ : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨ρ,y,t,_⟩ := r.calibrate (m:=m₀) hl ht b (by unfold m₀; simp) (by unfold m₀; simp)
  exact ⟨p,γ,A,m,bound₀,f,t.mass_along (by omega) ht y (by unfold m₀; simp) (retain r)⟩

end Stop

end Step

#print axioms Step.Stop.retain
#print axioms Step.Stop.fixed_small

end YMCS.Torus.WilsonLoop.Time
