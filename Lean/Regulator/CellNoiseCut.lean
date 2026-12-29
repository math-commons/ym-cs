import CellScan
import RejectCover
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {M : Shape} {l : ℕ+} {s : ℝ}

/-- Guard just the right-translated link noise, with the actual predictor
including the fallback. No face restrictions enter this cut. -/
def guardNoise (l : ℕ+) (M : Shape) (ρ : ℝ) : Cut l M where
  accept U V := if ∀ e, defect ((V * (predict l M U)⁻¹) e) ≤ ρ then 1 else 0
  meas := by
    let L : Field (fine l M) × Field M → Field M := fun p => p.2 * (predict l M p.1)⁻¹
    have h : Measurable L := measurable_snd.mul ((meas_predict l M).comp measurable_fst).inv
    have b : MeasurableSet {p | ∀ e, defect (L p e) ≤ ρ} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun e => measurableSet_le
        (defect_continuous.measurable.comp ((measurable_pi_apply e).comp h)) measurable_const
    exact Measurable.ite b measurable_const measurable_const
  lo _ _ := by split <;> norm_num
  hi _ _ := by split <;> norm_num

/-- On rejection return one. On acceptance read the future test.
Both integrals use the original normalization. -/
def rejectOr (c : Cut l M) (p : 0 ≤ s) (f : Test M) : Test (fine l M) where
  w U := (c.fail p).w U + (Test.back c p f).w U
  meas := (c.fail p).meas.add (Test.back c p f).meas
  lo U := add_nonneg (Test.lo _ _) (Test.lo _ _)
  hi U := by
    rw [c.complement p]
    have h : (Test.back c p f).w U ≤ (Test.back c p (Test.sure M)).w U := by
      refine integral_mono (Test.joint_int _ _ p U) (Test.joint_int _ _ p U) ?_
      intro V
      exact mul_le_mul_of_nonneg_left (f.hi V) (c.nn _ _ _)
    linarith only [h]

lemma noise_point (p : 0 ≤ s) (ρ : ℝ) (f : Test M) (U : Field (fine l M)) :
    (rejectOr (guardNoise l M ρ) p f).w U ≤
      noiseCost M s ρ + (Test.back (Cut.whole l M) p f).w U := by
  have g : Covers (guardNoise l M ρ) (noneLeft _) (noneLeft _) ρ := by
    intro X Y t
    exact Or.inl (if_pos t)
  have j := g.back p U
  have e : (Test.back (Cut.whole l M) p (noneLeft M)).w U = 0 := by
    simp only [Test.back,Test.joint,noneLeft,mul_zero,integral_zero]
  rw [e,show (noneLeft _).w U = 0 from rfl,zero_add,zero_add] at j
  refine add_le_add j ?_
  refine integral_mono (Test.joint_int _ _ p U) (Test.joint_int _ _ p U) ?_
  exact fun V => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((guardNoise l M ρ).hi U V) (Cut.kernel_nn s U V)) (f.lo V)
end
end YMCS.Torus.Vacuum.Forest
