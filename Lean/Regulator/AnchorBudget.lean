import AnchorPrice

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

open Metric
lemma slot_positions (a : Letter l M J) (j : J) (hj : j ∈ (external a).support) :
    q j ∈ points q a := (Set.Finite.mem_toFinset _).mpr (low_present q _ _ hj)

lemma links (a : Letter l M J) (x : Free l M) (h : x ∈ (input s q G).S a) :
    rawPlace x ∈ points q a := (Set.Finite.mem_toFinset _).mpr (high_present q _ _ h)

lemma covers (a : Letter l M J) :
    ∀ y ∈ points q a, ∀ z ∈ points q a, dist y z ≤ span q a := by
  intro y hy z hz
  exact dist_le_diam_of_mem (Set.toFinite _).isBounded
    ((Set.Finite.mem_toFinset _).mp hy) ((Set.Finite.mem_toFinset _).mp hz)

theorem budget [LinearOrder (Free l M)] (b : Anchors s q C G) (a : Tuning s C P) :
    Budget (input s q G) P (s.r/2) 0 6 0 (weightLoss s * max 1 C)
      base gap (paid s q G) (span q) := by
  refine ⟨half_pos s.disk.data.pos,
    mul_nonneg (weightLoss_pos s).le (le_max_of_le_left zero_le_one),?_,?_,?_,?_,
    input_bound s q G,anchor_sum s q G a.radius b⟩
  · simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    rw [mul_comm]
    exact a.price
  · exact fun y => support_size (high y.val.2)
  · intro x
    let f : Flag ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [Flag,Axis])
    refine ⟨fun i => (f (flag i),Ward.Path.offset x.val.1 (home l M i)),?_,?_⟩
    · intro i j e
      obtain ⟨t,v⟩ := Prod.mk.inj e
      exact home_inj i j (f.injective t) (WilsonFree.offset_inj _ v)
    intro i j
    rw [gap,add_zero,dist_comm]
    exact (actualGrid _).axis _ _ _
  intro y x h
  apply covers q y _ (links s q G y x h)
  exact (Set.Finite.mem_toFinset _).mpr (Or.inl rfl)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
