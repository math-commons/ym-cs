import LocalLinks

/-!
# A unit parent coefficient and a real row of coarse differences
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
open YMCS.Marked.XJ.Match.Compatible
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {N : Shape} {q H G : ℝ}
variable {J K : Type} [Fintype J] [Fintype K]
open YMCS.Marked.XJ.Match.Compatible.LocalLift renaming diagonal → diagMass


abbrev Change (M : Shape) := Axis × Face M

def rootAt (z : Change M) := feet z.2

def FaceForm (p : Setup l τ k) (B : Branch l M β τ F) (H : ℝ) :=
  ∀ x i j e, ∃ w : Change M → ℝ,
    rent p (parent l M x) rootAt w ≤ H ∧
    ∀ v, incidence (((parent l M x,i),e),j) v + ∑ z, w z * rising z.1 z.2 v =
      (l.val:ℝ)^2 * diff (unrotated B) (((x,i),e),j) v

def readChange (z : Change M × Color) : Sensor M := pick z.1.2 z.1.1 z.2

def changeFee (p : Setup l τ k) (w : Change M → ℝ) (z : Change M × Color) : ℂ :=
  (w z.1:ℂ) / p.t * paint z.1.2 z.2

lemma change_value (p : Setup l τ k) (w : Change M → ℝ) (v : AngleSlot M) :
    ∑ z, changeFee p w z * (readChange z).linear p (Ward.Scalar.basis v) =
    Complex.ofReal (∑ z : Change M, w z * rising z.1 z.2 v) := by
  rw [Fintype.sum_prod_type,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  simp only [changeFee,readChange,mul_assoc,← mul_sum,extract p,Complex.ofReal_mul]
  have ht : (p.t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.pos.ne'
  field_simp

lemma change_price (p : Setup l τ k) (w : Change M → ℝ) (y : Site M) :
    payment p y readChange (changeFee p w) = 2 / p.t * rent p y rootAt w := by
  rw [payment,rent,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_two]
  simp only [changeFee,norm_mul,norm_div,paint_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg p.pos.le,Real.norm_eq_abs,readChange,pick,Sensor.base,rootAt]
  ring

lemma parent_cost (p : Setup l τ k) (y : Site M) (i j e : Axis) :
    payment p y (fun _ : Unit => Sensor.face y i j e) (fun _ => 1) = 1 := by
  simp [payment,pointCost,Sensor.base]

lemma next_factor (l : ℕ+) :
    (l.val:ℝ)^2 * Real.sqrt l.val = (Real.sqrt l.val)^5 := by
  have t := Real.sq_sqrt (show 0 ≤ (l.val:ℝ) by positivity)
  calc
    _ = ((Real.sqrt l.val)^2)^2 * Real.sqrt l.val := by rw [t]
    _ = _ := by ring

theorem face_ready (hl : 1 < Real.sqrt l.val) (h : Aligned B L) (y : FaceForm p B H)
    (x : Site (fine l M)) (i j e : Axis) :
    RowAt p L (parent l M x) (.face x i j e) (1 + 2/p.t*H) := by
  obtain ⟨w,b,r⟩ := y x i j e
  refine split_ready p _ _ (fun _ : Unit => Sensor.face (parent l M x) i j e)
    readChange (fun _ => 1) (changeFee p w)
    (fun _ => rfl) (fun _ => (next_factor l).le)
    (fun _ => ⟨fun _ => trivial,fun _ => trivial⟩) hl (by simp) ?_ ?_
  · rw [parent_cost,change_price]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (div_nonneg (by norm_num) p.pos.le))
  intro v
  rw [change_value,Fintype.sum_unique,one_mul,face_matrix,← incidence_eval,
    face_matrix,h v,Sensor.factor,Complex.real_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_add]
  exact congrArg Complex.ofReal (r v)

lemma weaken {o : Sensor (fine l M)} {y : Site M} (z : RowAt p L y o G) (b : G ≤ H) :
    RowAt p L y o H := by
  obtain ⟨r,v,s⟩ := z
  exact ⟨r,v.trans b,s⟩

lemma priced_two (hl : 1 < Real.sqrt l.val) (h : Aligned B L)
    (a : LinkForm p L G) (b : FaceForm p B H) :
    TwoRows p L (max G (1 + 2/p.t*H)) :=
  ⟨fun x i e => weaken (link_ready hl a x i e) (le_max_left _ _),
    fun x i j e => weaken (face_ready hl h b x i j e) (le_max_right _ _)⟩

#print axioms change_value
#print axioms change_price
#print axioms parent_cost
#print axioms next_factor
#print axioms face_ready
#print axioms weaken
#print axioms priced_two

end YMCS.Descent.First
