import IntervalAdvance
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)

lemma append {n : ℕ} (p : Single l s D P) (d : 0 ≤ D) (x : Product l h D n B Q) :
    Product l h D (n+1) (Cells.start l ∘ B) (P.join Q) := by
  constructor
  · intro i
    change l.val * (H i).val = _
    rw [x.size,pow_succ',mul_assoc]
  · intro y i
    rw [Function.comp_apply,Cells.start_val,x.start,pow_succ',mul_assoc]
  · intro y i
    change (Q.dest (P.dest y) i).val = _
    rw [x.dest,p.parent,parent_val,Nat.div_div_eq_div_mul,pow_succ']
  · have a := ratio_pos l
    have t : 0 ≤ rise l D n := by unfold rise; positivity
    have w : 0 ≤ fall l s D n := by unfold fall faceStart; positivity
    rw [rise,fall,pow_succ',pow_succ',pow_succ',mul_assoc (_*_*_)]
    exact advance h B P Q p x.bounds (by positivity) t w

inductive Local (l : ℕ+) (s D : ℝ) {H : Shape} : {W : Shape} → Map W H → Prop where
  | rows (P : Map (fine l H) H) (test : Single l s D P) : Local l s D P

lemma attach {n : ℕ} (d : 0 ≤ D) {W : Shape} (R : Map W H)
    (p : Local l s D R) (x : Product l h D n B Q) :
    ∃ f, Product l h D (n+1) f (R.join Q) := by
  cases p with
  | rows P g => exact ⟨_,append h B P Q g d x⟩

theorem iterate (d : 0 ≤ D) {N : ℕ} {G : ℕ → Shape} (R : ∀ i, Map (G i) (G (i+1)))
    (steps : ∀ i < N, Local l s D (R i)) (j : ℕ) (v : j ≤ N) (i : ℕ) (a : i ≤ j) :
    ∃ f, Product l h D (j-i) f (pieceMap R i j a) := by
  induction a using Nat.decreasingInduction with
  | self =>
    rw [pieceMap,trivial_interval,Nat.sub_self]
    exact ⟨_,empty_product h l D _⟩
  | of_succ i b ih =>
    obtain ⟨f,x⟩ := ih
    rw [pieceMap,longer R b,show j-i = j-(i+1)+1 by omega]
    exact attach h f _ d _ (steps i (b.trans_le v)) x
end
end YMCS.AnalyticHistory.Powers
