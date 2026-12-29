import RankOne
/-! From five measurements to a common asymptotic trace and a uniform separation above the surviving cluster on large spatial tori. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

open Torus.ObservationGrid
variable {g H : ℝ} {k : ℤ} {P : Period → ℝ}

def Result (F : Box) (r : ℕ) :=
  ∃ (z : ℝ) (d : ℕ) (μ : ℝ), 0 < d ∧ d ≤ r ∧ 0 < μ ∧ Uniform F z (log d) ∧
  Fast F z d (pref d) μ ∧ ∀ S : Spectrum F, ∀ K : ℝ, 1 ≤ K →
    (∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L),
      ∀ y ∈ Set.Icc L (K*L), Cluster (weights S z t x y) d (pref d*exp (-μ*L))) ∧
    (∀ᶠ L : ℝ in atTop, ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      Split (S.L x y) d L (z*(x*y)) (pref d*exp (-μ*L)) μ)

theorem Stable.result (s : Stable F r) (a : Trace F) : Result F r := by
  obtain ⟨z,d,μ,i,j,m,l,h⟩ := s.fast a
  exact ⟨z,d,μ,i,j,m,l,h,fun S _ k => ⟨h.cluster i l S k,h.band i l S m k⟩⟩

theorem five_result (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R)
    (hr : 0 < r) (p : Small (box P R) r) (hm : 0 < M)
    (e : ready r M (3440*delta (box P R))) (b : ℝ) :
    Result (box (slide P b) R) r :=
  (actual_stable hg w hR hr p hm e b).result (actual_trace hg w hR b)

theorem sharp_result (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R)
    (i : delta (box P R) ≤ 1/51200) (j : exp (logB (box P R)) ≤ 5/4) (b : ℝ) :
    Result (box (slide P b) R) 1 := by
  have a := actual_trace hg w hR b
  refine (one_stable a (square_continuous w hR b) ?_ ?_).result a
  · rwa [(pressure_cancel P R b).1]
  rwa [(pressure_cancel P R b).2]

theorem raw_result (k : ℤ) (hg : 0 < g) (hR : 0 < R) (hH : 0 < H) :
    ∃ P, Candidate g k P ∧ TrueLimit g k P ∧ (base H R).NeBot ∧
    (∀ ε : ℝ, ε ≤ 1/102400 → Witness g k H R ε 1 →
      ∀ b : ℝ, Result (box (slide P b) R) 1) ∧
    (∀ r : ℕ, 0 < r → ∀ M : ℝ, 0 < M → ∀ ε : ℝ,
      256*ε*((r:ℝ)+1) ≤ 1 → ready r M (6880*ε) → Witness g k H R ε r →
      ∀ b : ℝ, Result (box (slide P b) R) r) := by
  obtain ⟨P,w,u,_⟩ := Descent.common_profile k hg
  refine ⟨P,w,u,base_live hH hR,?_,?_⟩
  · intro ε he p b
    obtain ⟨s,a⟩ := p.small hg w hH hR (by norm_num; linarith)
    have d := s.2
    norm_num at d
    exact sharp_result hg w hR (by linarith) (by linarith) b
  intro r hr M hm ε hε e p b
  obtain ⟨s,a⟩ := p.small hg w hH hR hε
  exact five_result hg w hR hr s hm (ready_mono e (by linarith only [a])) b

end LimitRank

end Exterior
end YMCS.Five
end
