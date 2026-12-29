import ReferenceMass
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Cells Prediction Schur.Estimate LatticePaths
open YMCS.RootCount YMCS.Vertices YMCS.OutputRow YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.HighForm.Series
noncomputable section
variable {M N : Shape} {l : ℕ+} {s τ t r m H C q : ℝ} {P : Parameters}
    {Y : Laws M} {J : Laws (fine l M)} {D : Window l M}
    {A : Field (fine l M) → ℝ} {V : Field M} {U : Field (fine l M)}
    {W : Form (Slice.bare l M τ A V U)}

inductive LawIndex where
  | signed
  | empty
  | paired

def component (Y : Laws M) (i : LawIndex) : Field M → ℂ :=
  match i with
  | .signed => Y.a
  | .empty => ec Y
  | .paired => pc Y

theorem component_admitted (a : Y.Regular) (i : LawIndex) : Admitted (component Y i) := by
  cases i
  · exact a.a
  · exact a.e
  · exact a.p

theorem component_out (i : LawIndex) (h : 0 ≤ s) :
    component (J.out D.cut h) i V = D.cut.applyK s (component J i) V := by
  cases i
  · rfl
  · exact congrFun (D.cast s J.e) V
  · exact congrFun (D.cast s J.p) V

/-- A local formula has no measurability or invariance requirement.
Its values outside Q never enter the proof. -/
structure Profile (M : Shape) where
  Q : Set (Field M)
  val : LawIndex → Field M → ℂ

def Profile.exact (T : Profile M) (Y : Laws M) :=
  ∀ V ∈ T.Q, ∀ i, component Y i V = T.val i V

def Profile.initial (M : Shape) (β : ℝ) (k : ℤ) : Profile M :=
  ⟨Set.univ,component (Laws.start M β k)⟩

variable {T : Profile (fine l M)}

def Lifted (T : Profile M) (V Z : Field M) :=
  Z ∈ T.Q ∧ ∃ g, rotate g V = Z

theorem Lifted.read {T : Profile M} {Z : Field M} (a : Lifted T V Z)
    (x : T.exact Y) (f : Y.Regular) (i : LawIndex) : component Y i V = T.val i Z := by
  obtain ⟨m,g,rfl⟩ := a
  exact ((component_admitted f i).inv g V).symm.trans (x _ m i)

/-- The representatives may be chosen separately at each evaluation.
No change of variables by a field-dependent rotation is performed. -/
structure Pull (T : Profile (fine l M)) (W : Form (Slice.bare l M τ A V U))
    (t r : ℝ) where
  center : Field (fine l M)
  input : Modes l M → Field (fine l M)
  base : Lifted T U center
  fits : ∀ X ∈ Window.balls l M r, Lifted T (moved W t X) (input X)

namespace Pull
variable (d : Pull T W t r)

def expression (i : LawIndex) (X : Modes l M) :=
  T.val i (d.input X) / T.val i d.center * adjust W t X

theorem identity (x : T.exact J) (f : J.Regular) (i : LawIndex)
    (X : Modes l M) (h : X ∈ Window.balls l M r) :
    d.expression i X = varying W (component J i) t X := by
  rw [expression,← (d.fits X h).read x f i,← d.base.read x f i]
  simp only [varying,moved,adjust,mul_assoc]
end Pull

end
end YMCS.Torus.Vacuum.Forest
