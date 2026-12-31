import ParityOddCluster
/-!
# A purely linear sufficient test for continuum nontriviality

Take the mesh limit first, at fixed positive separation. No common
rate of convergence in the separation is required.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Cluster
open Vacuum.Comparison
variable {L g : ℝ} (m : ℕ+) (j : ℕ) (hL : 0 < L)

variable {p : Controls}

variable {R M : ℝ}

theorem continuum_odd (hg : 0 < g) (hR : 0 ≤ R)
    (test : ∃ᶠ j in atTop, LinearTest m j hL p R M g) :
    distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im ≤
      -(2 * reserve g) + M * distance L (fraction m) +
        oddRemainder p R g (distance L (fraction m)) :=
  le_of_tendsto_of_frequently (scaled_limit m hg hL)
    (test.mono fun j => finite_odd m j hL hg hR)

theorem one_distance (hg : 0 < g) (hR : 0 ≤ R)
    (test : ∃ᶠ j in atTop, LinearTest m j hL p R M g)
    (small : M * distance L (fraction m) + oddRemainder p R g (distance L (fraction m)) ≤
      reserve g) :
    Signal hg (geom m hL) := by
  apply signal_of_negative hg _
  refine neg_of_mul_neg_right ?_ (pow_pos (geom m hL).distance_pos 5).le
  linarith only [continuum_odd m hL hg hR test,small,reserve_pos hg]

lemma sep_limit (L : ℝ) : Tendsto (fun m => distance L (fraction m)) atTop (𝓝 0) := by
  have f : Tendsto (fun m : ℕ+ => (m.val:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 fun n =>
      (eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+)).mono fun m h =>
        le_trans (Nat.le_succ n) h
  have q : Tendsto fraction atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (f.const_mul_atTop (by norm_num : (0:ℝ) < 16))
  have d : Tendsto (fun m => distance L (fraction m)) atTop (𝓝 0) := by
    simpa only [distance,mul_zero,zero_mul] using (q.const_mul 2).mul_const L
  exact d

theorem odd_signal (hg : 0 < g) (hR : 0 ≤ R)
    (test : ∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop, LinearTest m j hL p R M g) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h := by
  have d := sep_limit L
  have tail : Tendsto (fun m => M * distance L (fraction m) +
      oddRemainder p R g (distance L (fraction m))) atTop (𝓝 0) := by
    simpa only [oddRemainder,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (d.const_mul M).add ((d.const_mul (History.oddPrice p R * (g/4)^2)).add
        ((d.pow 2).const_mul (p.rough*(g/4)^3)))
  intro ε hε
  obtain ⟨m,ok,u,r⟩ := (test.and_eventually ((d.eventually (gt_mem_nhds hε)).and
    (tail.eventually (ge_mem_nhds (reserve_pos hg))))).exists
  exact ⟨fraction m,geom m hL,u,one_distance m hL hg hR ok r⟩

#print axioms continuum_odd
#print axioms one_distance
#print axioms odd_signal
end YMCS.Torus.ParityClover.Grid
end
