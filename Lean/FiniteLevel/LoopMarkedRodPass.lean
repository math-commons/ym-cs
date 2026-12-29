import LoopMarkedRodTicket
/-!
# Uniformity over all independent erasures after a chronological insertion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)
variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Major p a s d debt P) (q : Q ⊆ P)

lemma cap_next (y : i ∉ P) :
    cap s d debt (insert i P) U = Real.exp (fee s debt U i) * cap s d debt P U := by
  rw [cap,cap,sum_insert y,add_sub_assoc,Real.exp_add]

include b h g in
theorem Major.next (y : i ∈ J) (z : i ∉ P) (t : P ⊆ round J level i) :
    Major p a s d debt (insert i P) := by
  intro R sub U
  by_cases r : i ∈ R
  · have v : R.erase i ⊆ P := by
      intro j q
      exact (mem_insert.mp (sub (mem_of_mem_erase q))).resolve_left (mem_erase.mp q).1
    have k := g.ticket U P (R.erase i) i b h v y (notMem_erase _ _) t
    rw [insert_erase r] at k
    rw [cap_next U P i z]
    refine (norm_le_norm_sub_add _ (process p a s (R.erase i) U)).trans ?_
    have d₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (fee s debt U i))
      (cap_pos U s P d debt).le
    rw [add_mul,one_mul] at d₀
    exact (add_le_add k (g _ v U)).trans d₀
  have u : R ⊆ P := by
    intro j hj
    exact (mem_insert.mp (sub hj)).resolve_left (by intro e; exact r (e ▸ hj))
  exact (g R u U).trans (b.cap_mono U (insert i P) P (insert_subset_iff.mpr ⟨y,h⟩)
    (subset_insert i P))

#print axioms cap_next
#print axioms Major.next
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

