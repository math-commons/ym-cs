import FirstInteraction

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)


abbrev Flag := (Unit ⊕ Unit) ⊕ (Unit ⊕ Axis)

def flag : RootIndex l M → Flag :=
  Sum.elim (Sum.elim (fun _ => .inl (.inl ())) (fun _ => .inl (.inr ())))
    (Sum.elim (fun _ => .inr (.inl ())) (fun i => .inr (.inr i.val.2)))

theorem home_inj (i j : RootIndex l M) (h : flag i = flag j) (e : home l M i = home l M j) :
    i = j := by
  rcases i with ((i|i)|i|i) <;> rcases j with ((j|j)|j|j) <;>
    simp [flag] at h <;> simp [home,whereAt] at e ⊢
  · exact e
  · exact source_inj l M e
  · exact e
  · exact Subtype.ext (Prod.ext e h)

def rootPrice (s : Scale l m H) := YMCS.RootCount.price 6 (s.r/2) 0

theorem homes (x : Site (fine l M)) :
    ∑ i, Real.exp (-(s.r/2) * dist (locate x) (locate (home l M i))) ≤ rootPrice s := by
  let f : Flag ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [Flag,Axis])
  have p := s.disk.data.pos
  refine shells (by positivity : (0:ℝ) < s.r/2)
    (fun i => dist (locate x) (locate (home l M i)))
    (fun i => (f (flag i),YMCS.Ward.Path.offset x (home l M i))) ?_ ?_
  · intro i j e
    obtain ⟨t,v⟩ := Prod.mk.inj e
    exact home_inj i j (f.injective t) (offset_inj _ v)
  · intro i j
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis x (home l M i) j

def supportAt (n : Slot l M →₀ ℕ) : Finset (Free l M) := n.support.image Prod.fst

lemma support_size (n : Slot l M →₀ ℕ) : (supportAt n).card ≤ deg n := by
  refine card_image_le.trans ?_
  rw [deg,slots,card_sigma]
  simp only [card_range]
  have f (i) (h : i ∈ n.support) : 1 ≤ n i :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
  simpa using sum_le_sum f


end
end YMCS.Torus.Vacuum.Slice
