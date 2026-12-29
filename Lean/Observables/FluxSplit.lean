import FluxExpansion

/-!
# A linear link row with separate leading mass and local curl costs
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial

def Split (r : ℝ) (x : Site (fine l M)) (u : Row M) (a b : ℝ) :=
  ∃ (c : Row M) (w : Face M → ℝ), (∑ j, |c j|) ≤ a ∧
    mass l r x c ≤ b ∧ carries r l x feet w ≤ b ∧
    u = c + ∑ z, w z • incidence z

lemma Split.mono (h : Split r x u a b) (e : a ≤ a') (f : b ≤ b') :
    Split r x u a' b' := by
  obtain ⟨d,w,p,t,j,m⟩ := h
  exact ⟨d,w,p.trans e,t.trans f,j.trans f,m⟩

lemma blank (r : ℝ) (x : Site (fine l M)) : Split r x 0 0 0 := by
  exact ⟨0,0,by simp [mass,carries]⟩

lemma Split.add (h : Split r x u a b) (g : Split r x v a' b') :
    Split r x (u+v) (a+a') (b+b') := by
  obtain ⟨d,w,p,t,j,m⟩ := h
  obtain ⟨f,z,q,s,k,n⟩ := g
  refine ⟨d+f,w+z,?_,(plus _ _ _).trans (add_le_add t s),?_,?_⟩
  · refine le_trans ?_ (add_le_add p q)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_add_le ..
  · refine le_trans ?_ (add_le_add j k)
    rw [carries,carries,carries,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (Real.exp_pos _).le
  simp only [m,n,Pi.add_apply,add_smul,sum_add_distrib]
  abel

lemma Split.scale (h : Split r x u a b) (t : ℝ) :
    Split r x (t • u) (|t| * a) (|t| * b) := by
  obtain ⟨d,w,p,s,j,m⟩ := h
  refine ⟨t • d,t • w,le_trans ?_ (mul_le_mul_of_nonneg_left p (abs_nonneg t)),
    le_trans ?_ (mul_le_mul_of_nonneg_left s (abs_nonneg t)),
    le_trans ?_ (mul_le_mul_of_nonneg_left j (abs_nonneg t)),?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum,le_refl]
  · simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (mul_left_comm ..)
  · simp only [carries,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum,mul_assoc,le_refl]
  simp only [m,smul_add,smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul]

lemma Split.neg (h : Split r x u a b) : Split r x (-u) a b := by simpa using h.scale (-1)

lemma Split.sub (h : Split r x u a b) (g : Split r x v a' b') :
    Split r x (u-v) (a+a') (b+b') := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Split.shift (h : Split r y u a b) (p : 0 ≤ r)
    (e : dist (scaledSite l x) (scaledSite l y) ≤ c) :
    Split r x u a (Real.exp (r*c)*b) := by
  obtain ⟨d,w,g,s,j,m⟩ := h
  refine ⟨d,w,g,(Assembly.Smoothing.MatrixData.shift p _ _ _ e).trans
    (mul_le_mul_of_nonneg_left s (Real.exp_pos _).le),
    le_trans ?_ (mul_le_mul_of_nonneg_left j (Real.exp_pos _).le),m⟩
  rw [carries,carries,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Powers.penalty,Powers.penalty,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ p
  refine (dist_triangle _ (unitAt l.val y) _).trans (add_le_add ?_ le_rfl)
  rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),one_div] at e
  rw [unitAt,unitAt,Ward.Path.scaled (by positivity)]
  exact e

#print axioms Split.mono
#print axioms blank
#print axioms Split.add
#print axioms Split.scale
#print axioms Split.neg
#print axioms Split.sub
#print axioms Split.shift

end YMCS.Descent.Flux
