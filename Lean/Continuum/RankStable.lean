import RankRound
/-! The eventual rank from one exterior test. No extra pressure assumption or limiting shape classification is needed. -/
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

variable {S : Spectrum F} {T : ℝ}

def Stable (F : Box) (r : ℕ) :=
  ∃ (z : ℝ) (d : ℕ), 0 < d ∧ d ≤ r ∧ Uniform F z (log d)

theorem eventual_rank (a : Trace F) (hr : 0 < r) (hm : 0 < M) (h : startTest F r 1 M) :
    Stable F r := by
  obtain ⟨S⟩ := spectra a
  obtain ⟨N,v⟩ := expanding S hr hm h
  have p : 0 < (2:ℝ)^N := by positivity
  obtain ⟨z,w⟩ := v.pressure p
  obtain ⟨A,_,l⟩ := v.cube_limit p w
  have q := v.uniform p w l
  obtain ⟨d,i,j,e⟩ := v.integer p w q
  exact ⟨z,d,i,j,by rwa [← e,log_exp]⟩

theorem five_stable (a : Trace F) (c : ContinuousOn (onSquare F) square) (hr : 0 < r)
    (p : Small F r) (hm : 0 < M) (e : ready r M (3440*delta F)) :
    Stable F r := eventual_rank a hr hm (start_of_five a c p hm e)

open Torus.ObservationGrid
variable {g : ℝ} {k : ℤ} {P : Period → ℝ} {L : ℕ → ℝ}

theorem actual_stable (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R)
    (hr : 0 < r) (p : Small (box P R) r) (hm : 0 < M)
    (e : ready r M (3440*delta (box P R))) (b : ℝ) :
    Stable (box (slide P b) R) r := by
  refine five_stable (actual_trace hg w hR b) (square_continuous w hR b) hr ?_ hm ?_
  · rw [Small,(pressure_cancel P R b).1,(pressure_cancel P R b).2]
    exact p
  rwa [(pressure_cancel P R b).1]

theorem sequence_stable (hg : 0 < g) (w : Candidate g k P)
    (l : Tendsto L atTop atTop)
    (a : Tendsto (fun i => delta (box P (L i))) atTop (𝓝 0))
    (b : ∀ᶠ i in atTop, exp (logB (box P (L i))) ≤ C) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ i in atTop, 0 < L i ∧
      ∀ z : ℝ, Stable (box (slide P z) (L i)) r := by
  obtain ⟨r,p,v⟩ := sequence_start hg w l a b
  refine ⟨r,p,?_⟩
  filter_upwards [v 1 one_pos] with i q
  exact ⟨q.1,fun z => eventual_rank (actual_trace hg w q.1 z) p one_pos (q.2 z)⟩

end LimitRank

end Exterior
end YMCS.Five
end
