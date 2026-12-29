import ProbeAlphabet
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices Torus Torus.Vacuum
noncomputable section
variable {ι α : Type} [LinearOrder ι] [Fintype ι] {P Q : Parameters}
  {V : Input ι α Colour.Triple ℂ} {src : α → Bool} {q : ℝ}

theorem repriced (p : Setup P Q q) (r : Row V P) (src : α → Bool) :
    Row (insertSquare P V src) Q := by
  intro F i
  have y := r F.toLeft i
  rw [sum_filter] at y
  have j := added_price P F.toRight i
  rw [sum_filter,← toLeft_disjSum_toRight (u := F),sum_disjSum,p.cost]
  refine le_trans (add_le_add (le_trans ?_ y) (le_trans ?_ j)) (by linarith [P.hc])
  · refine sum_le_sum fun a _ => ?_
    simp only [Input.charge,insertSquare,Sum.elim_inl,p.radius]
    by_cases e : src a = false
    · simp [e]
    simp only [if_neg e,norm_zero,zero_mul,mul_zero]
    split
    · have := P.rp
      positivity
    · exact le_rfl
  · refine sum_le_sum fun a _ => ?_
    simp only [Input.charge,insertSquare,Sum.elim_inr,p.radius,card_singleton,
      Nat.cast_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (amplitude_pos P).le]
    exact le_rfl

theorem inserted_test (p : Setup P Q q) (r : Row V P) (src : α → Bool) :
    SourceRows.Test (insertSquare P V src) Q squareFlag q := by
  refine ⟨repriced p r src,?_,p.large,p.cap,p.tiny,p.unit⟩
  rintro (a|j) h
  · cases h
  · exact ⟨le_rfl,rfl⟩

def square (P : Parameters) (X : ι → Colour.Triple) :=
  amplitude P * P.t^2 * ∑ i, ‖Input.clip P (X i)‖^2

omit [LinearOrder ι] [Fintype ι] in
lemma unchanged (p : Setup P Q q) (X : ι → Colour.Triple) (a : α) :
    (insertSquare P V src).term Q X (.inl a) =
      if src a = false then V.term P X a else 0 := by
  by_cases e : src a = false <;>
    simp only [Input.term,insertSquare,Input.clip,Sum.elim_inl,p.step,p.size,e,
      if_true,Bool.true_eq_false,if_false,smul_zero]
  rfl

omit [LinearOrder ι] [Fintype ι] in
lemma one_added (p : Setup P Q q) (X : ι → Colour.Triple) (i : ι) (j : Axis) :
    (insertSquare P V src).term Q X (.inr (i,j)) =
      (↑(amplitude P * P.t^2 * ‖Input.clip P (X i) j‖^2):ℂ) := by
  change (Q.t^2 * ∏ _ : Fin 2, (Input.clip Q (X i)) j) • (↑(amplitude P):ℂ) = _
  rw [prod_const,card_univ,Fintype.card_fin,Complex.real_smul,Real.norm_eq_abs,sq_abs]
  simp only [Input.clip,p.size,p.step]
  push_cast
  ring

end
end YMCS.PhysicalRows
