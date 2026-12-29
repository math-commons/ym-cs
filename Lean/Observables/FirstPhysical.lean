import FirstDown

/-!
# An unconditional inverse cube bound on the actual tree-slice differential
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


def DifferenceExtension (B : Branch l M β τ F) (μ D : ℝ) :=
  ∀ u : Axis, ∀ i : Face (fine l M), ∃ a : Face M → ℝ,
    measured B u i = ∑ z, a z • rising u z ∧
      carries μ l (feet i) feet a ≤ D / (l.val:ℝ)^3

lemma descend_first (B : Branch l M β τ F) (resp : Evaluates h A B)
    (link : ∀ u, ∃ R, FirstAction A R u ∧ PricedFirst l R μ D) (hm : 0 ≤ μ) (hd : 0 ≤ D) :
    DifferenceExtension B (μ/3) D := by
  rintro u ⟨⟨⟨x,i⟩,k⟩,j⟩
  obtain ⟨R,a,b⟩ := link u
  rcases lt_trichotomy i j with e|e|e
  · exact increasing_first B resp u a b hm x k i j e
  · subst j
    refine ⟨0,?_,?_⟩
    · funext v
      simp [measured,shiftFace,feet,AnalyticHistory.tail,focus_apply,curl]
    simp only [carries,Pi.zero_apply,abs_zero,zero_mul,sum_const_zero]
    positivity
  · obtain ⟨c,t,z⟩ := increasing_first B resp u a b hm x k j i e
    refine ⟨-c,?_,?_⟩
    · simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,← t]
      funext v
      simp only [measured,shiftFace,feet,AnalyticHistory.tail,Pi.neg_apply,Pi.sub_apply,
        focus_apply,curl,Complex.sub_re,Complex.add_re]
      ring
    simpa only [carries,Pi.neg_apply,abs_neg,feet,AnalyticHistory.tail] using z

def DifferenceTest (l : ℕ+) (τ μ D : ℝ) :=
  ∀ m M β (C : Torus.Schur.Cov (fine l M)) F,
    Assembly.Inputs.Stage l τ m (fine l M) β C F →
      ∀ B : Branch l M β τ F, DifferenceExtension B μ D

theorem first_difference (ht : 0 < τ) :
    ∃ μ D : ℝ, 0 < μ ∧ 0 < D ∧ ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → DifferenceTest l τ μ D := by
  let k : YM.RG.KernelChoices := ⟨τ⁻¹,1,1,1,inv_pos.mpr ht,one_pos,one_pos,one_pos⟩
  obtain ⟨μ,D,hm,hd,b⟩ := first_rows k
  refine ⟨μ/3,D,by positivity,hd,?_⟩
  intro l o hl m M β C F s B
  obtain ⟨n,h⟩ := common M
  obtain ⟨v,ea⟩ := actual_evaluates (k := k) ht rfl o hl s B h
  apply descend_first B ea _ hm.le hd.le
  intro u
  have g := b (fly o hl v) (c:=n) (f:=n*l) rfl u.succ
  exact ⟨_,g.1,g.2⟩

#print axioms descend_first
#print axioms first_difference

end YMCS.Descent.First
