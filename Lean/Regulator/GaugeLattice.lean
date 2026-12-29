import Mathlib.Tactic.Group
import TorusRegulator
open MeasureTheory Matrix
noncomputable section
namespace YMCS.Torus
variable {N : Shape}

/-! The concrete plaquette, the spin-color Wilson operator, and the
simultaneous change of link frames, including the antiperiodic seams. -/

lemma inv_mul (g : SU) : (g⁻¹).val * g.val = 1 :=
  mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g.property).1

lemma mul_inv (g : SU) : g.val * (g⁻¹).val = 1 :=
  mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1

lemma inv_adjugate (g : SU) : (g⁻¹).val = g.val.adjugate := by
  have h := g.val.adjugate_mul
  rw [(mem_specialUnitaryGroup_iff.mp g.property).2, one_smul] at h
  calc
    _ = (g.val.adjugate * g.val) * (g⁻¹).val := by rw [h, one_mul]
    _ = _ := by rw [mul_assoc, mul_inv, mul_one]

theorem real_trace (g : SU) : star g.val.trace = g.val.trace := by
  rw [← trace_conjTranspose, show g.valᴴ = (g⁻¹).val from rfl,inv_adjugate,
    trace_fin_two,trace_fin_two,adjugate_fin_two]
  exact add_comm _ _

theorem trace_le (g : SU) : g.val.trace.re ≤ 2 := by
  rw [trace_fin_two,Complex.add_re]
  linarith only [(Complex.re_le_norm _).trans (entry_le g.property 0 0),
    (Complex.re_le_norm _).trans (entry_le g.property 1 1)]

theorem energy_nonneg (U : Field N) : 0 ≤ energy U := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro i _
  linarith only [trace_le (face U x (i+1) (i+2))]

abbrev Frames (N : Shape) := Site N → SU

def rotate (g : Frames N) (U : Field N) : Field N :=
  fun p => g p.1 * U p * (g (step p.1 p.2))⁻¹

lemma steps (x : Site N) (i j : Axis) : step (step x i) j = step (step x j) i :=
  add_right_comm _ _ _

theorem face_rotated (g : Frames N) (U : Field N) (x : Site N) (i j : Axis) :
    face (rotate g U) x i j = g x * face U x i j * (g x)⁻¹ := by
  simp only [face,rotate,steps x j i,_root_.mul_inv_rev,inv_inv]
  group

lemma conjugated_trace (s : SU) (X : Matrix Color Color ℂ) :
    (s.val * X * (s⁻¹).val).trace = X.trace := by
  rw [trace_mul_cycle, inv_mul, one_mul]

theorem energy_rotated (g : Frames N) (U : Field N) :
    energy (rotate g U) = energy U := by
  unfold energy
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  rw [face_rotated]
  exact congrArg (fun z : ℂ => 1-z.re/2)
    (conjugated_trace (g x) (face U x (i+1) (i+2)).val)

abbrev Kernel (N : Shape) := Matrix (State N) (State N) ℂ
abbrev Block := Matrix Color Color ℂ

def cell (D : Kernel N) (x y : Site N) (s t : Spin) : Block :=
  Matrix.of fun c d => D (x,c,s) (y,d,t)

lemma cells {D E : Kernel N} (h : ∀ x y s t, cell D x y s t = cell E x y s t) : D = E := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  exact congrFun (congrFun (h x y s t) c) d

def diagonal (g : Frames N) : Kernel N :=
  Matrix.of fun a b =>
    if a.1 = b.1 then if a.2.2 = b.2.2 then (g a.1).val a.2.1 b.2.1 else 0 else 0

lemma diagonal_left (g : Frames N) (D : Kernel N) (x y : Site N) (s t : Spin) :
    cell (diagonal g * D) x y s t = (g x).val * cell D x y s t := by
  ext c d
  simp [cell,diagonal,mul_apply,Fintype.sum_prod_type,ite_mul]

lemma diagonal_right (g : Frames N) (D : Kernel N) (x y : Site N) (s t : Spin) :
    cell (D * diagonal g) x y s t = cell D x y s t * (g y).val := by
  ext c d
  simp [cell,diagonal,mul_apply,Fintype.sum_prod_type,mul_ite]

lemma diagonal_cell (g : Frames N) (x y : Site N) (s t : Spin) :
    cell (diagonal g) x y s t = if x=y ∧ s=t then (g x).val else 0 := by
  by_cases h : x=y <;> by_cases e : s=t <;> ext <;> simp [cell,diagonal,h,e]

lemma id_cell (x y : Site N) (s t : Spin) :
    cell (1 : Kernel N) x y s t = if x=y ∧ s=t then 1 else 0 := by
  by_cases h : x=y <;> by_cases e : s=t <;> ext <;> simp [cell,one_apply,h,e]

theorem diagonal_inverse (g : Frames N) : diagonal g * diagonal g⁻¹ = 1 := by
  apply cells
  intro x y s t
  rw [diagonal_left, diagonal_cell, id_cell, Pi.inv_apply]
  split <;> simp [mul_inv]

def channel (U : Field N) (i : Axis) (x y : Site N) : Block :=
  if step x i = y then (seam x i) • (U (x,i)).val else 0

lemma channel_entry (U : Field N) (i : Axis) (x y : Site N) (c d : Color) :
    channel U i x y c d = shift U i x y c d := by
  unfold channel shift
  split <;> rfl

lemma channel_rotated (g : Frames N) (U : Field N) (i : Axis) (x y : Site N) :
    channel (rotate g U) i x y = (g x).val * channel U i x y * (g y)⁻¹.val := by
  unfold channel
  split
  next h =>
    subst y
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  simp

def blockHop (U : Field N) (i : Axis) (x y : Site N) (s t : Spin) : Block :=
  ((1 - gamma i) s t / 2) • channel U i x y +
  ((1 + gamma i) s t / 2) • (channel U i y x)ᴴ

lemma block_formula (U : Field N) (x y : Site N) (s t : Spin) :
    cell (dirac U) x y s t =
      (2:ℂ) • cell (1 : Kernel N) x y s t -
      ∑ i, blockHop U i x y s t := by
  ext c d
  simp [cell,dirac,hop,blockHop,Matrix.sum_apply,channel_entry,one_apply,
    apply_ite]

lemma channel_back (g : Frames N) (U : Field N) (i : Axis) (x y : Site N) :
    (channel (rotate g U) i y x)ᴴ = (g x).val * (channel U i y x)ᴴ * (g y)⁻¹.val := by
  rw [channel_rotated,conjTranspose_mul,conjTranspose_mul,← mul_assoc]
  have f : ((g x)⁻¹.val)ᴴ = (g x).val := by
    change star (star (g x).val) = _
    rw [star_star]
  rw [f]
  rfl

theorem dirac_rotated (g : Frames N) (U : Field N) :
    dirac (rotate g U) = diagonal g * dirac U * diagonal g⁻¹ := by
  apply cells
  intro x y s t
  rw [diagonal_right,diagonal_left,Pi.inv_apply,block_formula, block_formula,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  · rw [id_cell]
    split
    next h => rw [h.1,mul_one,mul_inv]
    simp
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold blockHop
  rw [channel_back, channel_rotated]
  simp only [Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem determinant_rotated (g : Frames N) (U : Field N) (k : ℤ) :
    determinant k (rotate g U) = determinant k U := by
  have eq : (dirac (rotate g U)).det = (dirac U).det := by
    rw [dirac_rotated,det_mul,det_mul,mul_right_comm,← det_mul,diagonal_inverse,
      det_one,one_mul]
  simp only [determinant,eq]

theorem density_rotated (g : Frames N) (U : Field N) (β : ℝ) (k : ℤ) :
    density β k (rotate g U) = density β k U := by
  simp only [density,gauge,energy_rotated,determinant_rotated]

end YMCS.Torus
end
