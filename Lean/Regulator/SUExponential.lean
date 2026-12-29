import MatrixAngles
import CompactChart

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open NormedSpace Matrix
open scoped Matrix.Norms.Operator

/-- For two colors adjugation is linear. On every Lie algebra generator
below it acts in the same way as the conjugate transpose. -/
def adj : Block →L[ℝ] Block where
  toFun B := B.adjugate
  map_add' B C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,add_comm]
  map_smul' r B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  cont := continuous_id.matrix_adjugate

set_option backward.isDefEq.respectTransparency false in
lemma adj_exp (B : Block) : (exp B).adjugate = exp B.adjugate := by
  have e := adj.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have p (n : ℕ) : adj (B^n) = B.adjugate^n := adjugate_pow B n
  simp only [map_smul,p] at e
  change HasSum _ (exp B).adjugate at e
  exact e.unique (exp_series_hasSum_exp' (𝕂 := ℝ) B.adjugate)

set_option backward.isDefEq.respectTransparency false in
theorem compact (a : Axis → ℝ) : exp (algebra a) ∈ SU := by
  have b : (algebra a).adjugate = -algebra a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Vacuum.algebra,adjugate_fin_two]
  have c : (algebra a)ᴴ = -algebra a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Vacuum.algebra,conjTranspose_apply] <;> ring
  have e : exp (algebra a) * exp (-algebra a) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
  · rw [star_eq_conjTranspose,← exp_conjTranspose,c,e]
  · have h := mul_adjugate (exp (algebra a))
    rw [adj_exp,b,e] at h
    have g := congrArg (fun B : Block => B 0 0) h.symm
    simpa using g

def linksOf (a : Space M) : Field M := fun e => ⟨exp (algebra (a e)),compact _⟩

def fromAngles (X : Site M × Axis → Two (A J)) : Edges J M :=
  fun x i => if i.2 then exp (-X (x - Prediction.d M i.1,i.1)) else exp (X (x,i.1))

theorem reads {v : Value J} {X : Site M × Axis → Two (A J)} {a : Space M}
    (h : ∀ e, read v (X e) = algebra (a e)) :
    ReadAt v (fromAngles X) (linksOf a) := by
  rintro x ⟨i,b⟩
  cases b
  · change read v (exp (X (x,i))) = exp (algebra (a (x,i)))
    rw [read_exp,h]
  · exact neg_exp (X := X (x - Prediction.d M i,i))
      (g := linksOf a (x - Prediction.d M i,i)) (by rw [h]; rfl)

theorem angles_near {X : Site M × Axis → Two (A J)} {b : ℝ}
    (h : ∀ e i j, ‖X e i j‖ ≤ b) (hb : b ≤ 1/2) :
    ∀ x i, Near (fromAngles X x i) (4*b) := by
  intro x i
  rw [fromAngles]
  split
  · exact exp_near _ (by intro u v; rw [Matrix.neg_apply,norm_neg]; exact h _ _ _) hb
  · exact exp_near _ (h _) hb

end
end YMCS.MeanSeries
