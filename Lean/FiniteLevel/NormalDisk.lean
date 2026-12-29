import NormalRadial
/-!
# A real compact Gaussian estimate for any analytic insertion, uniform in the number of modes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory Metric
variable {ι : Type*} [Fintype ι]
variable {j : ℕ}


open Real
variable {L M B K : ℝ} {f : (ι → ℂ) → ℂ} {b : ι → ℂ}

def restrict (f : (ι → ℂ) → ℂ) (L : ℝ) (x : ι → ℝ) : ℂ :=
  if ‖x‖ ≤ L then f (place 1 x) else 0

namespace Disk
variable (h : Disk f L M)
include h

lemma nn : 0 ≤ M := (norm_nonneg _).trans (h.cost 0 h.inside)

lemma expansion : ∃ s : Series ι, s.f = f ∧ s.M = M ∧ s.L = L := by
  obtain ⟨p,hp⟩ := h.analytic 0 h.inside
  refine ⟨⟨L,M,h.pos,h.nn,f,fun j => poly (p j),?_,?_⟩,rfl,rfl,rfl⟩
  · intro j y
    rw [poly_eval]
    exact h.coefficient hp j y
  · intro y hy
    simp_rw [poly_eval]
    exact h.value hp hy

lemma integrable (b : ι → ℂ) : Integrable (fun x => restrict f L x * weight b x) := by
  have c : Continuous (place (1 : ι → ℂ)) := by
    unfold place
    fun_prop
  have a : ContinuousOn (fun x => f (place 1 x)) (closedBall 0 L) :=
    h.analytic.continuousOn.comp c.continuousOn (by
      intro x hx
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      exact (plain_bound _).trans (by linarith only [hx,h.pos]))
  have w : Continuous (weight b) := by unfold weight kernel; fun_prop
  have i := (a.mul w.continuousOn).integrableOn_compact
    (μ := volume) (isCompact_closedBall _ _)
  have e : (fun x => restrict f L x * weight b x) =
      (closedBall 0 L).indicator (fun x => f (place 1 x) * weight b x) := by
    ext1 x
    simp [restrict, Set.indicator,mem_closedBall,ite_mul]
  rw [e]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr i

theorem estimate (big : 4*(j:ℝ) ≤ L^2)
    (hk : 1 ≤ K) (hr : ∀ i, (b i).re = 1) (ub : ∀ i, ‖b i‖ ≤ K)
    {z : ℂ} (hz : ‖z‖ ≤ 2*M) (near : ∀ y, ‖y‖ ≤ L → ‖f y-z‖ ≤ B) :
    ‖mean b (restrict f L) - z‖ ≤ B + 8*M*(1/2)^j*(√(2*K))^Fintype.card ι := by
  obtain ⟨s,u,v,w⟩ := h.expansion
  subst f M L
  have q := s.local_bound big hk hr ub (h.integrable b) hz near
  exact q.trans_eq (by unfold Series.fee; ring)

end Disk

#print axioms Disk.expansion
#print axioms Disk.integrable
#print axioms Disk.estimate

end YMCS.Normal
