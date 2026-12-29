import ExteriorActual
/-! The vanishing five-shape test implies a fixed-rank exterior start at every late scale. -/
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
variable {g : ℝ} {k : ℤ} {P : Period → ℝ} {L : ℕ → ℝ}

lemma enough (r : ℕ) (M : ℝ) :
    ∀ᶠ d : ℝ in 𝓝 0, 128*d*((r:ℝ)+1) ≤ 1 ∧ ready r M (3440*d) := by
  have a : Continuous (fun d : ℝ => 128*d*((r:ℝ)+1)) := by fun_prop
  have c : Continuous (fun d : ℝ => amp r*(amp r*(3440*d))) := by fun_prop
  have u : Continuous (fun d : ℝ => expense r (3440*d)) := by unfold expense; fun_prop
  have v : Continuous (fun d : ℝ => factor r * expense r (3440*d)) := by fun_prop
  filter_upwards [a.continuousAt.eventually (gt_mem_nhds (a := 1) (by simp)),
    c.continuousAt.eventually (gt_mem_nhds (a := 1/2) (by norm_num)),
    u.continuousAt.eventually (gt_mem_nhds (a := 1/2) (by norm_num [expense])),
    v.continuousAt.eventually (gt_mem_nhds (a := allowance r M 1)
      (by simpa [expense] using allowance_pos r M 1))] with d i j l m
  exact ⟨i.le,j.le,l.le,m.le⟩

theorem start_of_five (a : Trace F) (c : ContinuousOn (onSquare F) square)
    (p : Small F r) (hm : 0 < M) (e : ready r M (3440*delta F)) :
    startTest F r 1 M := by
  obtain ⟨d,i,j,h⟩ := a.uniform_fit c p
  exact fit_start a i j hm
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3440) a.curved.nonneg) e
    (z := F 1 1 1-log d) h

theorem sequence_start (hg : 0 < g) (w : Candidate g k P)
    (l : Tendsto L atTop atTop)
    (a : Tendsto (fun i => delta (box P (L i))) atTop (𝓝 0))
    (b : ∀ᶠ i in atTop, exp (logB (box P (L i))) ≤ C) :
    ∃ r : ℕ, 0 < r ∧ ∀ M : ℝ, 0 < M → ∀ᶠ i in atTop, 0 < L i ∧
      ∀ z : ℝ, startTest (box (slide P z) (L i)) r 1 M := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max C 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  refine ⟨r,by exact_mod_cast h₂,fun M hm => ?_⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0),a.eventually (enough r M),b]
    with i hi q u
  refine ⟨hi,fun z => start_of_five (actual_trace hg w hi z) (square_continuous w hi z)
    ?_ hm ?_⟩
  · rw [Small,(pressure_cancel P _ z).1,(pressure_cancel P _ z).2]
    exact ⟨q.1,(u.trans h₁.le).trans (by linarith)⟩
  rw [(pressure_cancel P _ z).1]
  exact q.2

end LimitRank

end Exterior
end YMCS.Five
end
