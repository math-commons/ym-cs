import AttachRows

/-!
# Exact density and field identities on the larger alphabet
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Rows
open YMCS.Vertices YMCS.CountableRows Real Torus Torus.Vacuum
variable {ι α η Y : Type} {n : ℕ}
variable (V : Input ι α Colour.Triple ℂ) (W : Input ι η Colour.Triple ℂ)
    (g : η → Fin n) (P : Parameters)

variable (v : α → ℂ) (w : η → ℂ) (s : Spare P) (X : ι ⊕ Fin n → Colour.Triple)
def separate (i : Fin n) (U : ι → Colour.Triple) : ℂ :=
  ∑' a, if g a = i then w a * W.term P U a else 0

theorem unchanged :
    TagMoment.density (attach V W g) (twice P s) (idTag g) (Sum.elim v w) X =
      Complex.exp (∑' a, v a * V.term P (X ∘ left) a) := by
  unfold TagMoment.density TagMoment.field
  rw [← Function.Injective.tsum_eq (g:=@Sum.inl α η) Sum.inl_injective]
  · rfl
  rintro (a | a) h
  · exact ⟨a,rfl⟩
  · exact False.elim (h (by simp [TagMoment.item,idTag]))

theorem one_tag (i : Fin n) :
    TagMoment.F (attach V W g) (twice P s) (idTag g) (Sum.elim v w) i X =
      separate W g P w i (X ∘ left) := by
  unfold TagMoment.F TagMoment.field
  rw [← Function.Injective.tsum_eq (g:=@Sum.inr α η) Sum.inr_injective]
  · unfold separate
    apply tsum_congr
    intro a
    simp only [TagMoment.item,idTag,Sum.elim_inr,Function.comp_apply,Option.some.injEq]
    rfl
  rintro (a | a) h
  · exact False.elim (h (by simp [TagMoment.item,idTag]))
  · exact ⟨a,rfl⟩

#print axioms unchanged
#print axioms one_tag

end YMCS.Marked.Rows
