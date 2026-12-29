import LoopMarkedReach

/-!
# Charging all admissible first letters of connected multisets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

lemma cover_sum {α β : Type} (I : Finset α) (T : Finset β)
    (g : α → ℝ) (p : β → α → Prop) [∀ j i, Decidable (p j i)]
    (ng : ∀ i, 0 ≤ g i) (a : ∀ i ∈ I, ∃ j ∈ T, p j i) :
    (∑ i ∈ I, g i) ≤ ∑ j ∈ T, ∑ i ∈ I with p j i, g i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨j,hj,h⟩ := a i hi
  exact le_trans (if_pos h).symm.le (single_le_sum
    (f:=fun k => if p k i then g i else 0)
    (fun k _ => by split; exact ng i; exact le_rfl) hj)

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

open YMCS.Activities
variable [LinearOrder ι] (F : Finset ι) (M : Finset (α →₀ ℕ))

def atFront := (M.biUnion Finsupp.support).filter (chargeable V.S F)

lemma all_first (a : ∀ m ∈ M, m ≠ 0) (h : ∀ m ∈ M, Reached V.S m.support F) :
    (∑ m ∈ M, amount (V.charge P) m) ≤
      ∑ i ∈ atFront V F M, ∑ m ∈ M with i ∈ m.support, amount (V.charge P) m := by
  refine cover_sum M (atFront V F M) (amount (V.charge P)) (fun i m => i ∈ m.support)
    (amount_pos (V.charge P) (V.charge_nn P)) ?_
  intro m hm
  have e (a : α) : (V.S a).Nonempty := ⟨_,V.incl a ⟨0,V.count a⟩⟩
  obtain ⟨j,hj,c⟩ := advancing V.S m F e (h m hm) (a m hm)
  exact ⟨j,mem_filter.mpr ⟨mem_biUnion.mpr ⟨m,hm,hj⟩,c⟩,hj⟩

lemma available (row : Row V P) :
    (∑ i ∈ atFront V F M, Real.exp (8*(V.S i).card) * V.charge P i) ≤ F.card * P.C := by
  refine le_trans (cover_sum (atFront V F M) F _ (fun x i => x ∈ V.S i)
    (fun i => mul_nonneg (Real.exp_pos _).le (V.charge_nn P i))
    (fun i hi => (mem_filter.mp hi).2)) ?_
  refine (sum_le_sum (s:=F) (fun x _ => row (atFront V F M) x)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

def smaller (a : α) := (M.filter fun m => a ∈ m.support).image (takeOne a)

lemma smaller_cost (a : α) :
    (∑ m ∈ M with a ∈ m.support, amount w m) = w a * (∑ m ∈ smaller M a, amount w m) := by
  have u : Set.InjOn (takeOne a) ↑(M.filter fun m => a ∈ m.support) := by
    intro i hi j hj e
    exact (take_restore i (mem_filter.mp hi).2).symm.trans
      (by rw [e,take_restore j (mem_filter.mp hj).2])
  rw [smaller,sum_image u,mul_sum]
  exact sum_congr rfl fun m hm => take_cost m (mem_filter.mp hm).2 w

omit [LinearOrder ι] in
lemma take_order {a : α} (ha : a ∈ m.support) :
    V.p a + highOrder V (takeOne a m) = highOrder V m := by
  rw [← order_unit V a,← order_add,take_restore m ha]

#print axioms cover_sum
#print axioms all_first
#print axioms available
#print axioms smaller_cost
#print axioms take_order
end YMCS.Torus.WilsonLoop.Marked.High
