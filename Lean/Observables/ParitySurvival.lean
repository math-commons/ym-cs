import ParityNormalization
import ParityGaussian

/-!
# Quantitative comparison for the interacting level-one sign

There are no auxiliary line arrays in the test. The reference number is
the first variation of a specified finite-dimensional Gaussian integral.
All comparisons are at fixed m as the mesh is removed. The one-sided
estimate on the weak-field integral remains open.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked.FiniteLevel.MixedUV
variable {g L : ℝ} (m : ℕ+) (hL : 0 < L)

/-- A uniform fraction of the guaranteed size of the Gaussian signal. -/
def reserve (g : ℝ) := 3 * Axial.minimum * Axial.Odd.floorValue g

theorem reserve_pos (hg : 0 < g) : 0 < reserve g :=
  mul_pos (mul_pos (by norm_num) Axial.positive) (Axial.Odd.floor_pos hg)

def model (g : ℝ) (j : ℕ) := Axial.Odd.prediction g (count m j) (gap j)

theorem model_bound (hg : 0 < g) (j : ℕ) : model m g j ≤ -(2 * reserve g) := by
  have q : 2 ≤ gap j := by unfold gap; omega
  have a := large m j
  have b : Axial.Odd.floorValue g ≤ Axial.Odd.response g (count m j) (gap j) :=
    Axial.Odd.response_lower hg rfl m.property q
  have c : Axial.minimum ≤ -maxwell m j := by linarith [maxwell_bound m j]
  have u := mul_le_mul c b (Axial.Odd.floor_pos hg).le (Axial.positive.le.trans c)
  rw [model,Axial.Odd.six g (by omega) (by omega)]
  change 6 * maxwell m j * _ ≤ _
  unfold reserve
  linarith only [u]

/-- A signed discrepancy. It includes the lattice Hessian error as well
as the interacting remainder. No comparison is built into this definition. -/
def excess (p : ℕ) (g : ℝ) (j : ℕ) := weakPair m hL p g j - model m g j

theorem continuum_margin (hg : 0 < g) (p : ℕ)
    (bound : ∃ᶠ j in atTop, excess m hL p g j ≤ reserve g) :
    distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im ≤ -reserve g := by
  apply le_of_tendsto_of_frequently (weakPair_limit m hL hg p)
  apply bound.mono
  intro j h
  unfold excess at h
  linarith only [model_bound m hg j, h]

theorem survival (hg : 0 < g) (p : ℕ)
    (bound : ∃ᶠ j in atTop, excess m hL p g j ≤ reserve g) :
    Signal hg (geom m hL) :=
  signal_of_negative hg _ (neg_of_mul_neg_right
    ((continuum_margin m hL hg p bound).trans_lt (neg_neg_of_pos (reserve_pos hg)))
    (pow_pos (geom m hL).distance_pos 5).le)

/-- If the signal fails, then *every* sufficiently fine mesh must
have a positive discrepancy above the same threshold, independent of m. -/
theorem obstruction (hg : 0 < g) (p : ℕ) (h : ¬ Signal hg (geom m hL)) :
    ∀ᶠ j in atTop, reserve g < excess m hL p g j := by
  by_contra! u
  exact h (survival m hL hg p u)

/-- A one-sided estimate with arbitrary finite constant is enough.
No interchange of the separation and mesh limits is required. -/
theorem of_linear_error (hg : 0 < g) (p : ℕ) {C : ℝ}
    (bound : ∃ᶠ m : ℕ+ in atTop, ∃ᶠ j in atTop,
      excess m hL p g j ≤ C * distance L (fraction m)) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h := by
  have f : Tendsto (fun m : ℕ+ => (m.val:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 fun n =>
      (eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+)).mono fun m h =>
        le_trans (Nat.le_succ n) h
  have q : Tendsto fraction atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (f.const_mul_atTop (by norm_num : (0:ℝ) < 16))
  have d : Tendsto (fun m => distance L (fraction m)) atTop (𝓝 0) := by
    simpa only [distance,mul_zero,zero_mul] using (q.const_mul 2).mul_const L
  have e := (d.const_mul C)
  rw [mul_zero] at e
  intro ε hε
  obtain ⟨m,ok,s,t⟩ := (bound.and_eventually ((d.eventually (gt_mem_nhds hε)).and
    (e.eventually (ge_mem_nhds (reserve_pos hg))))).exists
  exact ⟨fraction m,geom m hL,s,survival m hL hg p (ok.mono fun _ u => u.trans t)⟩

#print axioms model_bound
#print axioms continuum_margin
#print axioms survival
#print axioms obstruction
#print axioms of_linear_error

end YMCS.Torus.ParityClover.Grid
end
