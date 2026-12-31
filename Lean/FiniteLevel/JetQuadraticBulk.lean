import JetRealMoment
/-!
# Keep only the quadratic terms in the marks and in the bulk field

In the bulk, grade two alone would also retain the quartic interaction.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped ComplexConjugate Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)


def keep (a : α) :=
  if V.p a = 2 ∧ (tag a ≠ none ∨ V.d a = 2) then v a else 0

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma keep_quiet : Quiet V tag (keep V tag v) := by
  intro a _ p
  exact Or.inl (by simp [keep,p])

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma keep_mark (i : Fin n) : Y V P tag (keep V tag v) s i 2 = Y V P tag v s i 2 := by
  funext X
  apply tsum_congr
  intro a
  by_cases t : tag a = some i
  · by_cases p : V.p a = 2 <;> simp [keep,item,t,p]
  simp [item,t]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma keep_lead (i : Fin n) : lead V P tag (keep V tag v) s i = lead V P tag v s i := by
  funext X
  rw [lead,lead,← Y_two,← Y_two,keep_mark]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma outside (t : Option (Fin n)) {d : ℕ} (p : d ≠ 2) :
    part V P tag (keep V tag v) s t d = 0 := by
  funext X
  unfold part
  change _ = (0:ℂ)
  refine Eq.trans (tsum_congr (g:=fun _ => (0:ℂ)) ?_) (by simp)
  intro a
  by_cases e : V.p a = d <;> simp [e,item,keep,p]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
theorem keep_real (r : RealMarks V P tag v s) : RealPart V P tag (keep V tag v) s := by
  constructor
  · intro X
    rw [U,outside _ _ _ _ _ _ (by decide : 1 ≠ 2)]
    rfl
  · intro i X
    rw [keep_mark]
    exact r i 1 X
  · intro i X
    rw [Y,outside _ _ _ _ _ _ (by decide : 3 ≠ 2)]
    rfl
  intro i X
  rw [Y,outside _ _ _ _ _ _ (by decide : 4 ≠ 2)]
  rfl

#print axioms keep_real
end YMCS.Curvature.Jet.Response
end
