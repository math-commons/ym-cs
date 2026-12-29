import CloverShellTangentIncident
/-! The interaction on an arbitrary subset of the high positions is bounded there, with a possibly extensive bound used only for integrability. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open YMCS.Vertices YMCS.CountableRows
variable {α : Type*} [Fintype ι] [NormedAddCommGroup E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

def slot (A : Finset ι) (X : ι → E) (a : α) :=
  if V.S a ⊆ A then V.term P X a else 0

def field (A : Finset ι) (X : ι → E) := Complex.exp (∑' a, slot V P A X a)

lemma slot_bound (h : Row V P) (A : Finset ι) (X : ι → E) (a : α) :
    ‖slot V P A X a‖ ≤ V.charge P a * factor P := by
  unfold slot
  split
  · exact (vertex_local V P h a).bound X
  rw [norm_zero]
  exact (vertex_local V P h a).nn

lemma slot_sum (h : Row V P) (A : Finset ι) (X : ι → E) :
    Summable (slot V P A X) :=
  Summable.of_norm_bounded ((absolute V P h).mul_right (factor P)) (slot_bound V P h A X)

lemma field_local [Countable α] (h : Row V P) (A : Finset ι) :
    ∃ M, Local A M (field V P A) := by
  let c := ∑' a, V.charge P a * factor P
  refine ⟨Real.exp c,(Real.exp_pos _).le,?_,?_,?_⟩
  · apply Measurable.cexp
    apply Measurable.tsum (f := fun a x => slot V P A x a)
    intro a
    by_cases e : V.S a ⊆ A
    · simp only [slot,if_pos e]
      exact (vertex_local V P h a).meas
    simp only [slot,if_neg e]
    exact measurable_const
  · intro X
    rw [field,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (tsum_of_norm_bounded ((absolute V P h).mul_right _).hasSum (slot_bound V P h A X)))
  intro X Y w
  apply congrArg Complex.exp
  apply tsum_congr
  intro a
  unfold slot
  split
  · next t => exact (vertex_local V P h a).depends X Y fun j u => w j (t u)
  rfl

end YMCS.Marked.Patch
end
