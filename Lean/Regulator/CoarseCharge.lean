import CoarseInput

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

namespace Coarse

def allocation (C : ℝ) := extra s * (weightLoss s * max 1 C)

def totalPrice (C : ℝ) := allocation s C * RootCount.price (6*l.val^3) (rateOut s) 0

structure Ready (C : ℝ) (P : Parameters) : Prop extends Tuning s C P where
  space : totalPrice s C ≤ P.C
  grouped : P.t ≤ packCut l P.u
  /-- Uniform reserve for rotating complex coefficients on the tilt disk. -/
  tilt : 6*P.t < P.u
  room : 6*(P.C*P.δ/P.r) ≤ 1/4

theorem budget [LinearOrder (Free l M)] (b : Anchors s q C G) (a : Ready s C P) :
    Budget (weighted s q G) P (rateOut s) 0 (6*l.val^3) 0 (allocation s C)
      base sep (nominal s q G) (size q) := by
  have x : 0 < extra s := Real.exp_pos _
  refine ⟨rate_pos s,mul_nonneg x.le
    (mul_nonneg (weightLoss_pos s).le (le_max_of_le_left zero_le_one)),?_,?_,?_,?_,
    charge s q G,?_⟩
  · simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    exact a.space
  · exact fun y => support_size (high y.val.2)
  · intro u
    let f : (Flag × Residue l) ≃ Fin (6*l.val^3) :=
      Fintype.equivFinOfCardEq (by simp [Flag,Axis,Residue])
    refine ⟨fun i => (f (flag i,residue l M (home l M i)),
      Ward.Path.offset (cellOf u) (origin i)),?_,?_⟩
    · intro i j e
      obtain ⟨t,v⟩ := Prod.mk.inj e
      obtain ⟨z,g⟩ := Prod.mk.inj (f.injective t)
      exact home_inj i j z (cell_inj l M (Prod.ext g (WilsonFree.offset_inj _ v)))
    intro i j
    rw [sep,add_zero,dist_comm]
    exact (actualGrid _).axis _ _ _
  · intro y u h
    apply cover q y _ (contains s q G y u h)
    exact mem_image_of_mem (project l)
      (show locate (home l M y.val.1) ∈ points q y from
        (Set.Finite.mem_toFinset _).mpr (Or.inl rfl))
  intro F i
  simp_rw [cost_eq]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (anchor_sum s q G a.radius b F i) x.le

end Coarse
end
end YMCS.Torus.Vacuum.Slice.TwoFields
