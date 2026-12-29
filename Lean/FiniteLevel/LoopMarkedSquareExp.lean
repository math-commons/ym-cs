import LoopMarkedSquare
/-!
# All powers beyond the first vanish in a squarefree projection, including in the tail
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open NormedSpace
namespace Square
variable (U V : Finset (Fin n)) (i : Fin n) (a : ℂ) (F : Series (Fin n))

lemma trunc :
    entry (key U) (exp (letter i a) * F) =
      entry (key U) F + entry (key U) (letter i a * F) := by
  have h := (projection (key U)).hasSum
    ((exp_series_hasSum_exp' (𝕂:=ℝ) (letter i a)).mul_right F)
  change HasSum (fun k : ℕ =>
    entry _ (((k.factorial:ℝ)⁻¹ • letter i a ^ k) * F))
    (entry (key U) (exp (letter i a) * F)) at h
  rw [← h.tsum_eq,tsum_eq_sum (s := Finset.range 2)]
  · simp [sum_range_succ]
  intro k hk
  have p : 2 ≤ k := le_of_not_gt (fun g => hk (mem_range.mpr g))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [smul_mul_assoc,pow_add,pow_two,mul_assoc,mul_assoc,AbsoluteSeries.scale,twice]
  simp

lemma act :
    entry (key U) (exp (letter i a) * F) = entry (key U) F +
      if i ∈ U then a * entry (key (U.erase i)) F else 0 := by
  rw [trunc]
  congr 1
  by_cases h : i ∈ U
  · have k : key U = Finsupp.single i 1 + key (U.erase i) :=
      (add_sum_erase U (fun j => Finsupp.single j 1) h).symm
    rw [if_pos h,k,place]
  rw [if_neg h,below _ _ _ _ (by simp [key_at,h])]

#print axioms trunc
#print axioms act
end Square
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

