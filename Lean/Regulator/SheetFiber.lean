import SheetCluster
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}
    {proj : I → J} {d : ℕ} {z : E} {x : I → E}
variable [Fintype I] [DecidableEq J]

def fiber (proj : I → J) (i : I) := univ.filter fun j => proj j = proj i

def Degree (proj : I → J) (d : ℕ) := 0 < d ∧ ∀ i, (fiber proj i).card = d

def Exchange (proj : I → J) (R : ℝ) (P : (I → E) → ℝ) : Prop :=
  ∀ i j, proj i = proj j → ∀ y ∈ box J R, ∀ z ∈ closedBall (0:E) R,
    P (update (pull proj y) i z) = P (update (pull proj y) j z)

def lower (d : ℕ) (proj : I → J) (P : (I → E) → ℝ) (y : J → E) :=
  P (pull proj y) / d

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
lemma lower_cont (d : ℕ) (proj : I → J) (c : Continuous P) : Continuous (lower d proj P) :=
  (c.comp (pull_cont proj)).div_const _

omit [NormedAddCommGroup E] [DecidableEq I] in
lemma in_fiber (i j : I) : j ∈ fiber proj i ↔ proj j = proj i := by simp [fiber]

omit [NormedAddCommGroup E] in
lemma layer (y : J → E) (i : I) (z : E) :
    pull proj (update y (proj i) z) = paint (pull proj y) z (fiber proj i) := by
  funext j
  by_cases h : proj j = proj i
  · simp [pull,paint,fiber,h]
  simp [pull,paint,fiber,h]

omit [NormedAddCommGroup E] in
lemma layer_one (y : J → E) (i : I) (z : E) :
    pull proj (update y (proj i) z) =
      paint (update (pull proj y) i z) z ((fiber proj i).erase i) := by
  rw [layer]
  funext j
  by_cases e : j = i
  · subst j; simp [paint,fiber]
  simp [paint,e]

lemma siblings_cost (o i : I) (hb : 0 ≤ b) {A : Cover I J N}
    (n : (A.cell o hb).near i) :
    (∑ j ∈ (fiber A.proj i).erase i, a j) = other (A.cell o hb) a i := by
  have e : (fiber A.proj i).erase i = univ.filter (siblings (A.cell o hb) i) := by
    ext j
    simp only [mem_erase,in_fiber,mem_filter,mem_univ,true_and,siblings,n]
    exact ⟨fun ⟨p,q⟩ => ⟨q.symm,p.symm⟩,fun ⟨p,q⟩ => ⟨q.symm,p.symm⟩⟩
  rw [e,sum_filter]
  simp [other]

end Sheets
end YMCS.Gibbs
end
