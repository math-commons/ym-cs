import OrderFilter
import Mathlib.Data.Finsupp.Weight

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

variable {d : ℕ} {F : Series J}

lemma degree_count (m : J →₀ ℕ) : deg m = Finsupp.degree m := by
  simp [deg,slots,card_sigma,Finsupp.degree_apply]

lemma basis_count (s : Positions J) : deg (basis s) = s.card := by
  rw [degree_count,SeriesGradient.basis,map_sum]
  simp

theorem Starts.gradient (a : Starts (d+1) F) (i : J) : Starts d (partialRow F i) := by
  apply starts_limit (partial_bound F i (fun _ => ()) (le_refl (0:ℝ)) ()).1.hasSum
  intro m
  apply starts_sum
  intro z hz n hn
  rw [piece]
  split
  · rw [SeriesGradient.word,readAtom]
    split
    next h =>
      have e := congrArg deg h
      rw [basis_count,card_erase_of_mem hz] at e
      rw [a m (by unfold deg; omega),mul_zero]
    rfl
  exact map_zero (projection n)

theorem Starts.radial {s : ℝ} (a : Starts d F) (p : 0 ≤ s) (e : s ≤ 1) :
    Starts d (dilate s F) := by
  intro m h
  rw [dilate,twist_entry (fun n => fit_power n p e),a m h,mul_zero]

end
end YMCS.Degrees
