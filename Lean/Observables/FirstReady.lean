import FirstObserve

/-!
# The difference estimate discharges the third linear test for every step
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


def samples (p : Setup l τ k) (X : Torus.Field M → AngleSlot N → ℝ) (v : AngleSlot M) :=
  deriv (fun t : ℝ => X (expPoint p.t (t • Ward.Scalar.basis v))) 0

def TwoRows (p : Setup l τ k) (L : AngleSlot M → AngleSlot (fine l M) → ℝ) (H : ℝ) :=
  (∀ x i e, RowAt p L (parent l M x) (.link x i e) H) ∧
  (∀ x i j e, RowAt p L (parent l M x) (.face x i j e) H)

def TwoTests (p : Setup l τ k) (q H : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {Y T : Torus.Field (fine l M) → ℝ}
    {B : Branch l M β τ Y} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}, ClassicalEdge p B E U →
    ∃ X, InFrame p U X ∧ X 1 = 0 ∧
      (∀ e x i, LocalRead p (parent l M x) q (angleEntry X e x i)) ∧
      Aligned B (samples p X) ∧ TwoRows p (samples p X) H

def divided (l : ℕ+) (M : Shape) (x : Site N) : Site M := fun i => ↑((x i).val / l.val)

def Complete (p : Setup l τ k) (q H : ℝ) (U : Torus.Field M → Torus.Field N)
    (X : Torus.Field M → AngleSlot N → ℝ) :=
  InFrame p U X ∧ X 1 = 0 ∧
  (∀ e x i, LocalRead p (divided l M x) q (angleEntry X e x i)) ∧
  ∀ o, RowAt p (samples p X) (divided l M o.base) o H

structure Rates (p : Setup l τ k) (μ D : ℝ) : Prop where
  rate : p.s₂.r ≤ μ
  small : 3 * moveFactor p * D ≤ Real.sqrt l.val
  uniform : DifferenceTest l τ μ D

theorem single (r : Rates p μ D) (e : TwoTests p q H) (big : 1 ≤ H)
    {U : Torus.Field M → Torus.Field N} (v : OneStage p U) :
    ∃ X, Complete p q H U X := by
  obtain ⟨_,_,s⟩ := v
  cases s with
  | @cons M N β Y T B E U V d edge rest =>
    cases rest
    obtain ⟨X,ok,z,g,a,m,t⟩ := e edge
    obtain ⟨n,C,o⟩ := edge.origin
    refine ⟨X,ok,z,g,?_⟩
    intro w
    cases w with
    | link x i k => exact m x i k
    | face x i j k => exact t x i j k
    | delta x i j b c u =>
      exact delta_row p r.rate a (r.uniform n M _ C Y o B) r.small x i j b c u big

def Required (p : Setup l τ k) :=
  ∃ q H G, Allow p q H G ∧ 1 ≤ H ∧ TwoTests p q H

theorem apply_steps (r : Rates p μ D) (e : Required p) : DirectTests p := by
  obtain ⟨q,H,G,a,b,g⟩ := e
  refine ⟨q,H,G,1,a,one_pos,Filter.Eventually.of_forall ?_⟩
  intro d N Y β T path _
  obtain ⟨J,U,w⟩ := split_steps path
  have t (i : ℕ) : ∃ X, i < d → Complete p q H (U i) X := by
    by_cases hi : i < d
    · obtain ⟨X,v⟩ := single r g b (w.step i hi)
      exact ⟨X,fun _ => v⟩
    exact ⟨0,fun f => (hi f).elim⟩
  choose X h using t
  refine ⟨J,U,X,w,fun i y => ⟨(h i y).1,(h i y).2.1,(h i y).2.2.1⟩,?_⟩
  intro i y o
  obtain ⟨v,c,d,m,f,k⟩ := (h i y).2.2.2 o
  exact ⟨v,c,d,m,f,k⟩

#print axioms single
#print axioms apply_steps

end YMCS.Descent.First
