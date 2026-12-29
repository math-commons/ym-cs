import ScalarGerm
import FreshSeries
open Finset
namespace YMCS.Ward.Scalar
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
open scoped Classical
noncomputable section

variable {X : Type*} (u : X → ℝ)

def fitsUnit := ∀ i, |u i| ≤ 1

def realTest (h : fitsUnit u) := character (fun i => (u i:ℂ))
  (fun i => by simpa using h i)

theorem read (F : Series X) (h : fitsUnit u) :
    evaluate (realTest u h) F = value F u := by
  have t := (test (realTest u h)).hasSum (AbsoluteSeries.reconstruct F)
  refine (HasSum.tsum_eq (t.congr_fun ?_)).symm
  intro m
  rw [basis_eval,mul_comm]
  simp [realTest,character,power,slots,prod_sigma,Finsupp.prod]

theorem at_zero (F : Series X) : value F 0 = entry 0 F := by
  rw [value,tsum_eq_single 0]
  · simp [slots]
  intro m hm
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hz : (⟨i,0⟩ : Σ _ : X, ℕ) ∈ slots m :=
    mem_sigma.mpr ⟨hi,mem_range.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩
  rw [prod_eq_zero hz (by simp),mul_zero]

theorem centered_trim (F : Series X) : value (AnalyticHistory.trim F) 0 = 0 := by
  rw [at_zero,AnalyticHistory.trim_eq]
  change projection 0 _ = 0
  rw [map_sub]
  change entry 0 F - entry 0 (atom 0 (entry 0 F)) = 0
  rw [SpatialCost.readAtom,if_pos rfl,sub_self]

end
end YMCS.Ward.Scalar
