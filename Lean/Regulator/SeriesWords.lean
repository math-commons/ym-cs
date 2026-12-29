import EvaluateMean
import WordExchange

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells Prediction Schur.Estimate

/-- Both orientations are stored so that no conjugation of the
formal background variables is implicit in evaluating a reverse hop. -/
abbrev Edges (J : Type*) [AddCommMonoid J] (M : Shape) :=
  Site M → Dir → Two (A J)

def ReadAt (v : Value J) (L : Edges J M) (U : Field M) :=
  ∀ x i, read v (L x i) = ((links U).U x i).val

def word (L : Edges J M) (x : Site M) : List Dir → Two (A J)
  | [] => 1
  | i :: p => L x i * word L (x + (links (1:Field M)).shift i) p

lemma read_word {v : Value J} {L : Edges J M} {U : Field M} (h : ReadAt v L U)
    (x : Site M) (p : List Dir) :
    read v (word L x p) = ((links U).along x p).val := by
  induction p generalizing x with
  | nil => exact read_one _
  | cons i p ih =>
    rw [word,read_mul,h,ih,LatticePaths.Links.along]
    rfl

lemma word_near {L : Edges J M} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x i, Near (L x i) a)
    (x : Site M) (p : List Dir) (small : p.length * a ≤ 1/4) :
    Near (word L x p) (2 * p.length * a) := by
  induction p generalizing x with
  | nil => intro i j; simp [word]
  | cons i p ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at small ⊢
    have b : (p.length:ℝ) * a ≤ 1/4 := by linarith
    exact ((h x i).mul (ih _ b)).mono (by nlinarith [mul_le_mul_of_nonneg_left b ha])

lemma axis_length (i : Axis) (m n b : ℕ) (hm : m ≤ b) (hn : n ≤ b) :
    (axisWord i m n).length ≤ b := by
  simp [axisWord]
  omega

lemma walk_length (l : ℕ+) (r : Seeds l) : (walks l r).length ≤ 6 * (l.val - 1) := by
  let p (i : Axis) := (r.1 i).val + (r.2.1 i).val
  let q (i : Axis) := (r.2.2.1 i).val + (r.2.2.2 i).val
  have h (i) : (axisWord i (p i) (q i)).length ≤ 2 * (l.val - 1) := by
    apply axis_length
    · unfold p
      have u := (r.1 i).isLt
      have w := (r.2.1 i).isLt
      omega
    · unfold q
      have u := (r.2.2.1 i).isLt
      have w := (r.2.2.2 i).isLt
      omega
  change (ordered p q).length ≤ _
  simp only [ordered,List.length_append]
  have a := h 0
  have b := h 1
  have c := h 2
  omega

lemma staple_length (l : ℕ+) (i : Axis) (r : Seeds l) :
    (staple l i r).length ≤ 13*l.val := by
  simp only [staple,TreeQuotient.segment,TreeQuotient.rev,List.length_append,
    List.length_replicate,List.length_map,List.length_reverse]
  have h := walk_length l r
  omega

def meanWord (l : ℕ+) (M : Shape) (L : Edges J (fine l M)) (y : Site M) (i : Axis) :=
  (Fintype.card (Seeds l):ℝ)⁻¹ • ∑ r, word L (start l y) (staple l i r)

lemma mean_near {L : Edges J (fine l M)} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x i, Near (L x i) a)
    (small : 13 * l.val * a ≤ 1/4) (y : Site M) (i : Axis) :
    Near (meanWord l M L y i) (26 * l.val * a) := by
  let n := (Fintype.card (Seeds l) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let p (r : Seeds l) := word L (start l y) (staple l i r)
  have hp (r) : Near (p r) (26 * l.val * a) := by
    have t : ((staple l i r).length : ℝ) ≤ 13 * l.val := by exact_mod_cast staple_length l i r
    have b := mul_le_mul_of_nonneg_right t ha
    exact (word_near ha h _ _ (b.trans small)).mono (by linarith)
  have he : meanWord l M L y i - 1 = n⁻¹ • ∑ r, (p r - 1) := by
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
      inv_smul_smul₀ hn.ne']
    rfl
  intro u v
  change ‖(meanWord l M L y i - 1) u v‖ ≤ _
  rw [he,Matrix.smul_apply,Matrix.sum_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  have e := norm_sum_le_of_le univ (f := fun r => (p r-1) u v)
    (n := fun _ => 26 * l.val * a) (fun r _ => hp r u v)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ n⁻¹)).trans_eq (inv_mul_cancel_left₀ hn.ne' _)

end
end YMCS.MeanSeries
