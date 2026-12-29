import WilsonCost
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

open YMCS.RootCount YMCS.PhysicalRows YMCS.Ward.Path
variable {L : Origin l M → HighSeries l M} {P Q : Parameters} {C q : ℝ}

/-- The one-step cancellation at the actual regulator. The link width
and coefficient precede every site count and both couplings. Ω need not
have a uniform size. The density is integrated on a common compact cut. -/
theorem first_mass (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ m H, ∃ s : Scale l m H, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (M : Shape) [LinearOrder (Free l M)], ∃ (T : UnitWilson l M τ) (Ω : Set (Field M)),
      Ω ∈ 𝓝 1 ∧ IsCompact Ω ∧
      ∀ (β B t : ℝ), 0 < t → t ≤ δ/2 → B*t^2 = 1 → OutputUnits β l t →
        ∃ E : Window l M, ∃ h : 0 ≤ heat τ t,
          (∃ d : WilsonStep s T Ω k β B t E, d.Q.δ = δ) ∧
          ((Laws.start (fine l M) β k).out E.cut h).live 1 ∧
          |((Laws.start (fine l M) β k).out E.cut h).loss 1| ≤
            C * Fintype.card (Site M) / B^2 := by
  obtain ⟨m,H,s,g⟩ := first_chart l hl ht
  refine ⟨m,H,s,windowWidth s τ k,oneStepCost l (alpha s (price s τ k)),
    width_pos s τ k,oneStepCost_pos (alpha_pos s _),?_⟩
  intro M _
  obtain ⟨T,w,u⟩ := g M
  obtain ⟨Ω,y,b,q,r⟩ := first_windows s ht u
  refine ⟨T,Ω,y,b,?_⟩
  intro β B t a c i j
  obtain ⟨P,Q,f,e,h,b,d⟩ := simultaneous s (C := price s τ k) a c i
  obtain ⟨E,z⟩ := r P.t (P.δ/P.t)
  have j' : OutputUnits β l P.t := by rw [e]; exact j
  obtain ⟨v⟩ := certify s f e h b d j (mem_of_mem_nhds y)
    (fun V x => accounts_at s u f j' (q V x) (z V x))
  exact ⟨E,heat_pos ht a,⟨v,v.matched.size.trans v.width⟩,v.loss (heat_pos ht a)⟩

end
end YMCS.Torus.Vacuum.Comparison
