import FirstIndex

/-!
# The projected differential as a row on actual matrix entries
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}


abbrev Palette (M : Shape) := Axis × Face M × Color

def pigment (l : ℕ+) (a b : Color) (C : Axis → Face M → ℝ) (z : Palette M) : ℂ :=
  (((Real.sqrt l.val)^5:ℝ):ℂ)/2 * ink a b z.1 * (C z.1 z.2.1:ℂ) * paint z.2.1 z.2.2

def palette (l : ℕ+) (a b : Color) (u : Axis) (C : Axis → Face M → ℝ) : Coefficients M :=
  bundle (fun z : Palette M => pick z.2.1 u z.2.2) (pigment l a b C)

lemma palette_acts (p : Setup l τ k) (h : Aligned B L)
    (C : Axis → Face M → ℝ)
    (r : ∀ e, measured B u (((x,i),e),j) = ∑ z, C e z • rising u z)
    (a b : Color) (v : AngleSlot M) :
    (palette l a b u C).symbol p (Ward.Scalar.basis v) =
      (Real.sqrt l.val)^5 • (Sensor.delta x i j a b u).linear p (L v) := by
  rw [palette,bundle_symbol,Fintype.sum_prod_type,raw_delta p h,Complex.real_smul,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,r e,Finset.sum_apply,Complex.ofReal_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [pigment,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    mul_assoc,← mul_sum,extract p]
  ring

lemma pigment_size (l : ℕ+) (a b : Color) (C : Axis → Face M → ℝ) (e : Axis)
    (z : Face M) (d : Color) :
    ‖pigment l a b C (e,z,d)‖ ≤ (Real.sqrt l.val)^5/2 * |C e z| := by
  rw [pigment,norm_mul,norm_mul,norm_mul,paint_norm,mul_one,norm_div,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ (Real.sqrt (l.val:ℝ))^5),Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (ink_le ..)) (abs_nonneg _)

lemma palette_size (p : Setup l τ k) (hr : p.s₂.r ≤ μ)
    (a b : Color) (u : Axis) (C : Axis → Face M → ℝ)
    (g : ∀ e, carries μ l x feet (C e) ≤ D / (l.val:ℝ)^3) :
    (palette l a b u C).size p (parent l M x) ≤
      3 * moveFactor p * D / Real.sqrt l.val := by
  let s := Real.sqrt l.val
  have hs : 0 < s := by unfold s; positivity
  have sq : s^2 = (l.val:ℝ) := Real.sq_sqrt (by positivity)
  let E := fun z : Face M =>
    Real.exp (p.s₂.r * dist (locate (parent l M x)) (locate (feet z)))
  rw [palette,bundle_size,Fintype.sum_prod_type]
  refine le_trans (b := ∑ _e : Axis, moveFactor p * D / s) (sum_le_sum ?_) ?_
  · intro e _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ z : Face M, ∑ _d : Color, s^5/2 * |C e z| * E z := by
        refine sum_le_sum fun z _ => sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_right (pigment_size l a b C e z d) (Real.exp_pos _).le
      _ = s^5 * ∑ z : Face M, |C e z| * E z := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        rw [Fin.sum_univ_two]
        ring
      _ ≤ s^5 * (moveFactor p * (D / (l.val:ℝ)^3)) :=
        mul_le_mul_of_nonneg_left ((parent_sum p hr x feet _).trans
          (mul_le_mul_of_nonneg_left (g e) (move_pos _).le)) (by positivity)
      _ = _ := by rw [← sq]; field_simp
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by unfold s; ring)

def RowAt {N : Shape} (p : Setup l τ k) (L : AngleSlot M → AngleSlot N → ℝ)
    (y : Site M) (o : Sensor N) (H : ℝ) :=
  ∃ r : Coefficients M, r.size p y ≤ H ∧ (∀ j, Rising l o (r.index j)) ∧
    ∑ j, diagonal l o r j ≤ 1 ∧ (o.closed → r.closed) ∧
    ∀ v, r.symbol p (Ward.Scalar.basis v) = o.factor l • o.linear p (L v)

lemma delta_row (p : Setup l τ k) (hr : p.s₂.r ≤ μ) (h : Aligned B L)
    (rows : DifferenceExtension B μ D) (small : 3 * moveFactor p * D ≤ Real.sqrt l.val)
    (x : Site (fine l M)) (i j : Axis) (a b : Color) (u : Axis) {H : ℝ} (big : 1 ≤ H) :
    RowAt p L (parent l M x) (.delta x i j a b u) H := by
  choose C act size using fun e => rows u (((x,i),e),j)
  have t := (palette_size p hr a b u C (x:=x) size).trans
    (div_le_one_of_le₀ small (by positivity))
  refine ⟨palette l a b u C,t.trans big,fun _ => Or.inl rfl,?_,fun _ _ => trivial,
    fun v => palette_acts p h C act a b v⟩
  apply le_trans _ ((mass_le_size p _ _).trans t)
  exact sum_le_sum fun j _ => by
    unfold YMCS.Marked.XJ.Match.Compatible.LocalLift.diagonal
    split
    · exact le_rfl
    exact norm_nonneg _

#print axioms palette_acts
#print axioms pigment_size
#print axioms palette_size
#print axioms delta_row

end YMCS.Descent.First
