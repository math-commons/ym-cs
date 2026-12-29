import LocalSplit

/-!
# A real interpolation plus a priced coarse curl suffices on a link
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


def rent (p : Setup l τ k) (y : Site M) (x : J → Site M) (c : J → ℝ) :=
  ∑ j, |c j| * pointCost p y (x j)

def LinkForm (p : Setup l τ k) (L : AngleSlot M → AngleSlot (fine l M) → ℝ) (H : ℝ) :=
  ∀ x i e, ∃ (c : AngleSlot M → ℝ) (w : Face M → ℝ),
    (∑ z, |c z|) ≤ 1 ∧
    rent p (parent l M x) AnalyticHistory.tail c + rent p (parent l M x) feet w ≤ H ∧
    ∀ v, c v + ∑ z, w z * incidence z v = l.val * L v ((x,i),e)

def edgeSensor (z : AngleSlot M) := Sensor.link z.1.1 z.1.2 z.2

def faceSensor (z : Face M) := Sensor.face (feet z) z.1.1.2 z.2 z.1.2

lemma edge_linear (p : Setup l τ k) (z v : AngleSlot M) :
    (edgeSensor z).linear p (Ward.Scalar.basis v) =
    (if v = z then 1 else 0) := by
  simp [edgeSensor,Sensor.linear,Ward.Scalar.basis,apply_ite Complex.ofReal]

lemma face_linear (p : Setup l τ k) (z : Face M) (v : AngleSlot M) :
    (faceSensor z).linear p (Ward.Scalar.basis v) = (incidence z v:ℂ) := by
  rcases z with ⟨⟨⟨x,i⟩,e⟩,j⟩
  rw [incidence_eval]
  exact face_matrix ..

theorem link_ready (hl : 1 < Real.sqrt l.val) (y : LinkForm p L H)
    (x : Site (fine l M)) (i e : Axis) :
    RowAt p L (parent l M x) (.link x i e) H := by
  obtain ⟨c,w,m,a,r⟩ := y x i e
  refine split_ready p _ _ edgeSensor faceSensor (fun z => (c z:ℂ)) (fun z => (w z:ℂ))
    (fun _ => rfl) ?_ (fun g => False.elim g) hl ?_ ?_ ?_
  · intro z
    change (l.val:ℝ) * Real.sqrt l.val ≤ (l.val:ℝ)^2
    rw [sq]
    exact mul_le_mul_of_nonneg_left (root_small _) (by positivity)
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using m
  · simp only [payment,Complex.norm_real,Real.norm_eq_abs]
    exact a
  intro v
  conv_rhs => rw [Sensor.factor,Sensor.linear,Complex.real_smul]
  simp only [edge_linear,face_linear,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_add,r v]

#print axioms edge_linear
#print axioms face_linear
#print axioms link_ready

end YMCS.Descent.First
