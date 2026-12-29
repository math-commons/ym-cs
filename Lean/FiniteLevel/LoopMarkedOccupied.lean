import LoopMarkedJointLog

/-!
# Uniform estimate on all coefficients selected by distinct occupied slots
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

def visits (A : Set J) (n : J →₀ ℕ) : ℕ :=
  n.sum (fun j d => if j ∈ A then d else 0)

def separate (sit : I → Set J) (n : J →₀ ℕ) : Prop :=
  ∀ i, visits (sit i) n ≤ 1

lemma visits_add (A : Set J) (m n : J →₀ ℕ) :
    visits A (m+n) = visits A m + visits A n := by
  exact Finsupp.sum_add_index' (by intro; simp) (by intros; split <;> simp)

lemma visits_zero (A : Set J) (n : J →₀ ℕ) : visits A n = 0 ↔ misses A n := by
  rw [visits,Finsupp.sum,Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  refine ⟨fun h j hj g => Finsupp.mem_support_iff.mp hj ?_,fun h j hj => ?_⟩
  · simpa [g] using h j hj
  simp [h j hj]

lemma select_touch (P : (J →₀ ℕ) → Prop) (A : Set J) (F : Series J) :
    touch A (retain P F) = retain P (touch A F) := by
  apply Degrees.same
  intro n
  rw [touch_entry,retain_entry,retain_entry,touch_entry]
  split <;> split <;> rfl

variable {X : Type} {sit : I → Set J}
    {u : X → J → ℂ} {hide : Finset I → X → X}
    {Z : X → ℂ} {Y : I → Series J}

variable (d : Masks sit u hide)

include d in
lemma unique_integral [Fintype J] (s : Finset I) {F G : Series J}
    (f : Integrated u hide Z s F) (g : Integrated u hide Z s G) : F = G := by
  apply exp_identifies _ _ f.1 g.1
  filter_upwards [d.germ] with v hv
  obtain ⟨x,hx⟩ := hv
  rw [← hx,(f.2 x).2,(g.2 x).2]

include d in
theorem select_integral [Fintype J] [Fintype I] [Nonempty I]
    (g : RootLogs u hide Z Y) (W : I → Weight (J →₀ ℕ)) (b : I → ℝ)
    (h : ∀ i, cost (W i) (Y i) ≤ b i) :
    ∃ H, Integrated u hide Z univ H ∧ ∀ i, touch (sit i) H = Y i ∧
       ∀ P, cost (W i) (touch (sit i) (retain P H)) ≤ b i := by
  obtain ⟨H,f⟩ := integrate_logs d g univ
  refine ⟨H,f,?_⟩
  intro i
  have e := recover_log d g univ f i (mem_univ _)
  refine ⟨e,fun P => ?_⟩
  rw [select_touch,e]
  exact (retain_price _ _ _).trans (h _)

#print axioms visits_add
#print axioms visits_zero
#print axioms select_touch
#print axioms unique_integral
#print axioms select_integral
end YMCS.Torus.WilsonLoop.Marked
