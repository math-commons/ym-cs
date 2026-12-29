import KernelMeasure
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

lemma avg_frame {J : Type} [Fintype J] (w : J → ℂ) (U : J → Block) (a b : Block) :
    avg w (fun j => a * U j * b) = a * avg w U * b := by
  have e (V : J → Block) : avg w V = ∑ j, w j • V j := by
    ext i k
    simp [avg,Matrix.sum_apply]
  rw [e,e,Finset.mul_sum,Finset.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

lemma choose_frame (a b : SU) (U V : Block) :
    Prediction.choose (a.val * U * b.val) (a.val * V * b.val) =
      a.val * Prediction.choose U V * b.val := by
  have e : Prediction.size (a.val * U * b.val) = Prediction.size U := by
    rw [Prediction.size,det_mul,det_mul,(mem_specialUnitaryGroup_iff.mp a.property).2,
      (mem_specialUnitaryGroup_iff.mp b.property).2,one_mul,mul_one]
    rfl
  simp only [Prediction.choose,e]
  split <;> simp

lemma staple_end (l : ℕ+) (M : Shape) (U : Field (fine l M)) (x : Site M)
    (i : Axis) (r : Seeds l) :
    (links U).endAt (start l x) (staple l i r) = start l (x + d _ i) := by
  change start l x + TreeQuotient.offset (d _) (staple l i r) = _
  rw [aligned]
  have j (p q : List Dir) : TreeQuotient.offset (d (fine l M)) (p++q) =
      TreeQuotient.offset (d _) p + TreeQuotient.offset (d _) q := by
    simp [TreeQuotient.offset]
  rw [staple,j,j,TreeQuotient.length,← add_assoc (TreeQuotient.offset _ _),
    add_comm (TreeQuotient.offset _ (walks _ _)),add_assoc _ (TreeQuotient.offset _ _),
    (TreeQuotient.back (d _) (fun _ _ => 0) (start l x) (walks l r)).2,add_zero]

def cornersOf (l : ℕ+) (M : Shape) (g : Frames (fine l M)) : Frames M :=
  fun x => g (start l x)

/-- Both branches transform by the same pair of endpoint frames. -/
theorem covariance (l : ℕ+) (M : Shape) (g : Frames (fine l M)) (U : Field (fine l M)) :
    predict l M (rotate g U) = rotate (cornersOf l M g) (predict l M U) := by
  funext e
  rcases e with ⟨x,i⟩
  let p := TreeQuotient.segment i l.val
  let z := start l x
  let t := start l (x + d _ i)
  have ep : (links U).endAt z p = t := by
    change start l x + TreeQuotient.offset (d _) (TreeQuotient.segment i l.val) = _
    rw [TreeQuotient.length]
    exact (aligned x i).symm
  have e (r : Seeds l) : (links U).endAt z (staple l i r) = t := staple_end _ _ _ _ _ _
  let w := (grid l M).w
  apply Subtype.ext
  change prediction (rotate g U) z w (staple l i) p =
    (g z).val * prediction U z w (staple l i) p * ((g t)⁻¹).val
  simp only [prediction,rotated_word,e,ep,Submonoid.coe_mul]
  rw [avg_frame,choose_frame]

theorem same_prediction (l : ℕ+) (M : Shape) (U : Field (fine l M)) :
    predict l M (project l M U) = predict l M U := by
  rw [project,covariance]
  funext e
  simp [rotate,cornersOf,at_root]

lemma defect_frame (a g : SU) : defect (a * g * a⁻¹) = defect g := by
  have h : (a⁻¹).val * a.val = 1 := congrArg Subtype.val (inv_mul_cancel a)
  simp only [defect,Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle,h,one_mul]

lemma kernel_covariant (s : ℝ) (g : Frames (fine l M)) (U : Field (fine l M)) (V : Field M) :
    kernel l M s (rotate g U) (rotate (cornersOf l M g) V) = kernel l M s U V := by
  rw [kernel,covariance,kernel]
  congr 1
  unfold std
  refine prod_congr rfl fun e _ => ?_
  have h (a b v u : SU) :
      a * v * b⁻¹ * (a * u * b⁻¹)⁻¹ = a * (v * u⁻¹) * a⁻¹ := by group
  simp only [factor,Pi.mul_apply,Pi.inv_apply,rotate,h,defect_frame]

end Slice

end
end YMCS.Torus.Vacuum
