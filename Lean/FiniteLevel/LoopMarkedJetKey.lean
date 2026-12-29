import LoopMarkedJetResidual
/-!
# Disjoint singleton and pair Taylor coefficients at an incident slot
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
variable (N : Shape)
    (c : Fin n → ℂ) (q : Fin n → Fin n → ℂ) (i : Fin n)

def key : Option (Fin n) → (Var N n →₀ ℕ)
  | none => degree N i
  | some j => double N i j

def predicted : Option (Fin n) → ℂ
  | none => c i
  | some j => if j = i then q i i / 2 else q i j

lemma tag_injective : Function.Injective (degree N (n:=n)) := by
  intro a b h
  by_contra g
  have u := DFunLike.congr_fun h (Sum.inr a)
  simp [degree,g] at u

lemma tag_nonzero : degree N i ≠ 0 := by simp [degree]

lemma two_ne_one (j : Fin n) : double N i j ≠ degree N i := by
  simpa [double] using tag_nonzero N j

lemma two_injective : Function.Injective (double N i) :=
  fun _ _ h => tag_injective N (add_left_cancel h)

theorem key_injective : Function.Injective (key N i) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact ((two_ne_one N i b) h.symm).elim
  · exact ((two_ne_one N i a) h).elim
  exact congrArg some (two_injective N i h)

lemma entry_sum {ι : Type} (B : Finset ι) (g : ι → Series J) (u : J →₀ ℕ) :
    entry u (∑ j ∈ B, g j) = ∑ j ∈ B, entry u (g j) := map_sum (projection u) g B

theorem block_entry (a : Option (Fin n)) :
    entry (key N i a) (block N c q i) = predicted c q i a := by
  rw [block,AbsoluteSeries.add,AbsoluteSeries.add,entry_sum]
  have u (j k : Fin n) : double N i j = double N i k ↔ j = k :=
    (two_injective N i).eq_iff
  rcases a with _|a
  · simp [key,predicted,readAtom,two_ne_one]
  have f (j : Fin n) : degree N i ≠ double N i j := (two_ne_one N i j).symm
  by_cases h : a = i
  · subst a
    simp [key,predicted,readAtom,f,u]
  simp [key,predicted,readAtom,f,u,h,Ne.symm h]

lemma forgets (a : Option (Fin n)) : misses (angular N n) (key N i a) := by
  intro j hj
  rintro ⟨k,rfl⟩
  rw [Finsupp.mem_support_iff] at hj
  cases a <;> simp [key,double,degree] at hj

lemma keeps (a : Option (Fin n)) : ¬ misses (labels N i) (key N i a) := by
  intro h
  apply h (.inr i) _ (by simp [labels,tagSet])
  rw [Finsupp.mem_support_iff]
  cases a <;> simp [key,double,degree]

theorem projection_key (Z : Series (Var N n)) (a : Option (Fin n)) :
    entry (key N i a) (cut (angular N n) (touch (labels N i) Z)) =
      entry (key N i a) Z := by
  rw [cut,retain_entry,if_pos (forgets _ _ _),touch_entry,if_neg (keeps _ _ _)]

#print axioms key_injective
#print axioms entry_sum
#print axioms block_entry
#print axioms forgets
#print axioms keeps
#print axioms projection_key
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
