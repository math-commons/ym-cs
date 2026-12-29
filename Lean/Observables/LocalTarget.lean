import LocalFaces

/-!
# One uniform estimate for each individual real step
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


def RealTests (p : Setup l τ k) (Z : ℝ) :=
  ∃ H : ℝ, 0 ≤ H ∧
  ∀ {M : Shape} {β : ℝ} {Y T : Torus.Field (fine l M) → ℝ}
    {B : Branch l M β τ Y} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}, ClassicalEdge p B E U →
    FaceForm p B H ∧ ∃ X, InFrame p U X ∧ X 1 = 0 ∧
      (∀ e x i, LocalRead p (parent l M x) (Z/l.val) (angleEntry X e x i)) ∧
      Aligned B (samples p X) ∧ LinkForm p (samples p X) H

def reserve (Z : ℝ) := max 1 ((Real.exp 3)^2 * Z)

lemma funds (p : Setup l τ k) {Z : ℝ} (z : 0 ≤ Z) (r : p.s₂.r ≤ 1)
    (g : (2*reserve Z^5)^2 ≤ (l.val:ℝ)) (h : 0 ≤ H) :
    Allow p (Z/l.val) H (reserve Z) := by
  refine ⟨by positivity,le_max_left _ _,h,?_,?_⟩
  · rw [LocalLift.fee,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have e : moveFactor p ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
    apply le_trans _ (le_max_right _ _)
    have m := move_pos p
    gcongr
  exact Real.le_sqrt_of_sq_le g

theorem real_required {Z : ℝ} (z : 0 ≤ Z) (r : p.s₂.r ≤ 1)
    (g : (2*reserve Z^5)^2 ≤ (l.val:ℝ)) (hl : 32 ≤ l.val)
    (u : RealTests p Z) : Required p := by
  obtain ⟨H,h,q⟩ := u
  have j : 1 ≤ max H (1 + 2/p.t * H) :=
    le_trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (by norm_num) p.pos.le) h)) (le_max_right _ _)
  refine ⟨_,_,_,funds p z r g (zero_le_one.trans j),j,?_⟩
  intro M β Y T B E U edge
  obtain ⟨f,X,b,c,a,t,m⟩ := q edge
  have big : 1 < Real.sqrt (l.val:ℝ) :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow];exact_mod_cast (by omega : 1 < l.val))
  exact ⟨X,b,c,a,t,priced_two big t m f⟩

lemma factors (L : ℝ) :
    ∃ l m : ℕ+, Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧
      L < l.val ∧ L < m.val ∧ Nat.Coprime l.val m.val := by
  obtain ⟨n,t⟩ := exists_nat_gt L
  let a := 2*(n+32)+1
  have j : 32 ≤ a := by unfold a;omega
  refine ⟨⟨a,by omega⟩,⟨2*a+1,by omega⟩,⟨n+32,rfl⟩,⟨a,rfl⟩,j,?_,?_,?_,
    (Nat.coprime_mul_right_add_right a 1 2).mpr (Nat.coprime_one_right _)⟩
  · change 32 ≤ 2*a+1
    omega
  · exact t.trans_le (Nat.cast_le.mpr (show n ≤ a by unfold a;omega))
  exact t.trans_le (Nat.cast_le.mpr (show n ≤ 2*a+1 by unfold a;omega))

#print axioms funds
#print axioms real_required
#print axioms factors

end YMCS.Descent.First
