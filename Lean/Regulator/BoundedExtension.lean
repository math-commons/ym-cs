import PredictionWindow
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

def clamped (r x : ℝ) := max (-r) (min x r)

lemma clamped_bound (p : 0 < r) (x : ℝ) : |clamped (r/2) x| < r := by
  refine abs_lt.mpr ⟨?_,?_⟩
  · exact lt_max_of_lt_left (by linarith)
  · exact max_lt (by linarith) ((min_le_right _ _).trans_lt (half_lt_self p))

lemma clamped_eq {x : ℝ} (a : |x| < r) : clamped r x = x := by
  obtain ⟨b,c⟩ := abs_lt.mp a
  rw [clamped,min_eq_left c.le,max_eq_right b.le]

theorem bounded_extension (F : Field M → Space (fine l M))
    (p : 0 < q) (e : 0 < r) (a : ∀ V, Small q V → ContinuousAt F V)
    (h : ∀ V, Small q V → ‖F V‖ < r/2) :
    ∃ G : Field M → Space (fine l M), Continuous G ∧
      (∀ V, ‖G V‖ < r) ∧ ∀ V, Small (q/2) V → G V = F V := by
  obtain ⟨g,c,s⟩ := extend_real F p a
  refine ⟨fun V i j => clamped (r/2) (g V i j),?_,fun V => (field_box e).mpr
    fun _ _ => clamped_bound e _,?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_const.max (((continuous_apply j).comp
      ((continuous_apply i).comp c)).min continuous_const)
  intro V v
  ext i j
  dsimp only
  rw [s V v]
  exact clamped_eq ((field_box (half_pos e)).mp
    (h V (small_mono v (half_le_self p.le))) i j)

end
end YMCS.Torus.Vacuum.Slice.Continuation
