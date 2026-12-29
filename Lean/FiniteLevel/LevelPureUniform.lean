import LevelPureBare
/-!
# Choose one starting threshold for all prefixes up to a prescribed length
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}

def Works (l : ℕ+) (r q x : ℝ) (n : ℕ) :=
  ∀ {M : Shape} {β y : ℝ} {J : Laws M}
      {P : Plan l 1} {a δ p w s b d : ℝ} {k : ℤ}
      {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M},
      History P a δ p w s r k n M β C A G J b d →
      Quiet l x y n M β → Budget l n M β k q x y J

theorem outside_mono {x u : ℝ} (v : x ≤ u) (I : Laws M) :
    outside u I ≤ outside x I := by
  rw [outside_eq,outside_eq]
  refine integral_mono (I.ia.norm.indicator (MeasurableSet.univ.diff (borel _ u)))
    (I.ia.norm.indicator (MeasurableSet.univ.diff (borel _ x))) ?_
  exact Set.indicator_le_indicator_of_subset
    (fun U h => ⟨h.1,fun i => h.2 (fun t e f => (i t e f).trans v)⟩)
    (fun _ => norm_nonneg _)

theorem Quiet.weaken {x u y : ℝ} (v : x ≤ u) (h : Quiet l x y n M β) :
    Quiet l u y n M β := by
  induction n generalizing M β with
  | zero => trivial
  | succ n ih =>
    rw [Quiet] at h ⊢
    refine ⟨(measureReal_mono ?_).trans h.1,ih h.2⟩
    rintro Z ⟨e,t⟩
    exact ⟨e,v.trans_lt t⟩

theorem Works.weaken (f : Works l r q u n) (v : x ≤ u) : Works l r q x n := by
  intro M β y J P a δ p w s b d k C A G h z
  exact (f h (z.weaken v)).trans (add_le_add (outside_mono v _) le_rfl)

theorem prefixes (l : ℕ+) (hr : 0 < r) (N : ℕ) :
    ∃ x, 0 < x ∧ x ≤ r ∧ ∀ n ≤ N, Works l r r x n := by
  induction N with
  | zero =>
    obtain ⟨x,h,v,g⟩ := fixed l hr 0 hr
    exact ⟨x,h,v,fun n e => by obtain rfl := Nat.eq_zero_of_le_zero e; exact g⟩
  | succ N ih =>
    obtain ⟨x,h,v,g⟩ := ih
    obtain ⟨z,p,_,f⟩ := fixed l hr (N+1) hr
    refine ⟨min x z,lt_min h p,(min_le_left _ _).trans v,?_⟩
    intro n i
    rcases i.eq_or_lt with e|e
    · subst n
      exact Works.weaken f (min_le_right _ _)
    exact Works.weaken (g n (by omega)) (min_le_left _ _)

#print axioms outside_mono
#print axioms Quiet.weaken
#print axioms Works.weaken
#print axioms prefixes

end YMCS.Level.PureGuard
