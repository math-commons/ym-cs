import NewtonCycle
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

lemma bandIndex.widen (h : bandIndex R X F n) (x : X ≤ Y) (a : 0 < F) :
    bandIndex R Y F n := ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right x a.le)⟩

theorem BalancedTrace.extend (z : BalancedTrace U) (a : 0 < R) (v : 0 < c) (L : ℝ) :
    Extension U R c L L L := by
  obtain ⟨n,h⟩ := exists_nat_gt (L/(R/32))
  have b : L ≤ 2*R+n*(R/32) := by
    linarith only [(div_lt_iff₀ (show 0 < R/32 by positivity)).mp h,a]
  obtain ⟨E,w,p,t⟩ := Extension.iterate a v z n
  refine ⟨E,w,p,?_⟩
  filter_upwards [t,eventually_gt_atTop (0:ℝ)] with F q u i G e x y j s k d
  exact q i G e _ _ (j.widen b u) (s.widen b u) k (d.widen b u)

lemma AxisTrace.eq {f g : ℕ → ℝ} (h : AxisTrace f) (a : ∀ n, 0 < n → f n = g n) :
    AxisTrace g := by
  intro w
  obtain ⟨s,b,d⟩ := h w
  refine ⟨s,b,fun n p => ?_⟩
  simp only [← a n p]
  exact d n p

end
end YMCS.Torus.ShortTrace
