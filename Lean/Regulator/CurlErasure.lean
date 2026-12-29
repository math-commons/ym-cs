import CurlRegular

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

def commonFactor (l : ℕ+) (M : Shape) (x : Site (fine l M)) (i j : Axis)
    (p : Mode (fine l M)) :=
  p (residuePhase l x) / (straight l M p i * straight l M p j *
    (Cells.wave p).A l.val (Prediction.d (fine l M)))

lemma reversed : commonFactor l M x j i p = commonFactor l M x i j p := by
  rw [commonFactor,commonFactor,mul_comm (straight l M p j)]

lemma matching (s : Cells.symbol l M p j ≠ 0) (t : straight l M p i ≠ 0) :
    p (residuePhase l x) * crossed l M p i j =
    commonFactor l M x i j p * (Complex.normSq (Cells.symbol l M p j):ℂ) := by
  have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  have d : Cells.symbol l M p j = straight l M p j *
      (Cells.wave p).A l.val (Prediction.d (fine l M)) / l.val := rfl
  have g := (div_ne_zero_iff.mp (d ▸ s : straight l M p j *
      (Cells.wave p).A l.val (Prediction.d (fine l M)) / l.val ≠ 0)).1
  have a := (mul_ne_zero_iff.mp g).1
  have b := (mul_ne_zero_iff.mp g).2
  rw [crossed,commonFactor,← Complex.mul_conj,d]
  field_simp

def otherTerms (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j : Axis) (p : Mode (fine l M)) (q : Mode M) : ℂ :=
  let L := commonFactor l M x i j p
  (∑ r ∈ (Cells.fiber l q).erase p,
    (r (residuePhase l x) * crossed l M r i j -
      L * (Complex.normSq (Cells.symbol l M r j):ℂ)) * C r j) - L * τ

/-- Erasure occurs before any bound on the covariance at the chosen alias. -/
lemma erase_alias (C : Schur.Cov (fine l M)) (τ : ℝ) (hp : p ∈ Cells.fiber l q)
    (s : Cells.symbol l M p j ≠ 0) (t : straight l M p i ≠ 0) :
    carried l C x i j q =
      commonFactor l M x i j p * (Schur.step l M τ C q j:ℂ) + otherTerms l τ C x i j p q := by
  have m := matching x i j p s t
  simp only [otherTerms,carried,Schur.step,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul]
  rw [sum_erase_eq_sub hp,m,sub_self,zero_mul,sub_zero]
  simp only [sub_mul,sum_sub_distrib,mul_add,mul_sum,← mul_assoc]
  ring

theorem regular_parts (hp : p ∈ Cells.fiber l q) (z : q ≠ 0)
    (s : ∀ b, Cells.symbol l M p b ≠ 0)
    (h : Schur.Positive (Schur.step l M τ C)) :
    diagonal l τ C x i j q =
      commonFactor l M x i j p + otherTerms l τ C x j i p q / Schur.step l M τ C q i ∧
    residual l τ C x i j q =
      Schur.k q i * (otherTerms l τ C x i j p q -
        otherTerms l τ C x j i p q *
          ((Schur.step l M τ C q j:ℂ) / Schur.step l M τ C q i)) := by
  have e (b) : straight l M p b ≠ 0 := fun g => s i (blind b i p g)
  have nz : (Schur.step l M τ C q i:ℂ) ≠ 0 := by exact_mod_cast (h q i).ne'
  have v : diagonal l τ C x i j q =
      commonFactor l M x i j p + otherTerms l τ C x j i p q / Schur.step l M τ C q i := by
    rw [diagonal,if_neg z,erase_alias x j i p q C τ hp (s i) (e j),reversed,
      add_div,mul_div_cancel_right₀ _ nz]
  refine ⟨v,?_⟩
  rw [residual,v,erase_alias x i j p q C τ hp (s j) (e i)]
  ring

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
