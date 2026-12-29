import LoopTimeUnitFacts
/-!
# Testing changes of lattice histories against arbitrary bounded-time spectators
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open History
abbrev Film (I : Type) := I → Tape ℤ

/-- The history remains visible from the reflection site after any bounded nonnegative delay. -/
def Visible (G : Grid I) (f : Filter I) (X : Film I) : Prop :=
  ∀ {r : I → ℤ} {t : ℝ}, G.At f r t → (∀ᶠ j in f, 0 ≤ r j) →
    ∀ᶠ j in f, Front (G.box j) (move (r j) (X j))

def Matches (G : Grid I) (f : Filter I) (l : ℕ) (X Y : Film I) : Prop :=
  ∀ Z : Film I, G.Visible f Z → Tendsto (fun j =>
    pair (G.beta j) l (G.loops j) (Z j) (X j) -
      pair (G.beta j) l (G.loops j) (Z j) (Y j)) f (𝓝 0)

variable {X Y Z : Film I}

lemma visible_empty (G : Grid I) (f : Filter I) : G.Visible f (fun _ => []) :=
  fun _ _ => Eventually.of_forall fun _ _ h => by cases h

lemma Visible.front (h : G.Visible f X) : ∀ᶠ j in f, Front (G.box j) (X j) := by
  simpa only [move_zero] using h (at_zero G f) (Eventually.of_forall fun _ => le_rfl)

lemma Visible.shift (h : G.Visible f X) (a : G.At f z t) (p : ∀ᶠ j in f, 0 ≤ z j) :
    G.Visible f (fun j => move (z j) (X j)) := by
  intro r s b q
  simp only [move_move]
  exact h (a.add b) ((p.and q).mono fun _ e => add_nonneg e.1 e.2)

lemma Visible.insert (h : G.Visible f X) (d : G.Grows f) (i : ℕ) :
    G.Visible f (fun j => put i (X j)) := by
  intro r s b q
  filter_upwards [q,(b.add b).period_lt d,h b q] with _ p k u
  exact front_shift_put i p k u

lemma Matches.refl (G : Grid I) (f : Filter I) (l : ℕ) (X : Film I) : G.Matches f l X X := by
  intro _ _
  simp only [sub_self]
  exact tendsto_const_nhds

lemma Matches.trans (h : G.Matches f l X Y) (k : G.Matches f l Y Z) : G.Matches f l X Z := by
  intro B p
  simpa only [sub_add_sub_cancel,zero_add] using (h B p).add (k B p)

lemma Matches.shift (h : G.Matches f l X Y) (a : G.At f z t) (p : ∀ᶠ j in f, 0 ≤ z j) :
    G.Matches f l (fun j => move (z j) (X j)) (fun j => move (z j) (Y j)) := by
  intro B q
  have b (j) (x : Tape ℤ) : pair (G.beta j) l (G.loops j) (move (z j) (B j)) x =
      pair (G.beta j) l (G.loops j) (B j) (move (z j) x) := by
    simpa using pair_move (G.beta j) l (G.loops j) (z j) 0 (B j) x
  simpa only [b] using h _ (Visible.shift q a p)

lemma pair_put (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (i : ℕ) (x y : Tape ℤ) :
    pair β l C (put i x) y = pair β l C x (put i y) := by
  rw [pair_eq,pair_eq]
  apply congrArg (expectation β l)
  funext U
  simp only [reverse,put,retime_cons,neg_zero,read_cons]
  ring

lemma Matches.insert (h : G.Matches f l X Y) (d : G.Grows f) (i : ℕ) :
    G.Matches f l (fun j => put i (X j)) (fun j => put i (Y j)) := by
  intro B q
  simpa only [pair_put] using h _ (Visible.insert q d i)

lemma Matches.moment (h : G.Matches f l X Y) :
    Tendsto (fun j => Time.moment (G.beta j) l (G.loops j) (X j) -
      Time.moment (G.beta j) l (G.loops j) (Y j)) f (𝓝 0) := by
  simpa only [pair,reverse,retime,List.map_nil,List.nil_append] using h _ (G.visible_empty f)

end Grid

#print axioms Grid.visible_empty
#print axioms Grid.Visible.front
#print axioms Grid.Visible.shift
#print axioms Grid.Visible.insert
#print axioms Grid.Matches.refl
#print axioms Grid.Matches.trans
#print axioms Grid.Matches.shift
#print axioms Grid.pair_put
#print axioms Grid.Matches.insert
#print axioms Grid.Matches.moment

end YMCS.Torus.WilsonLoop.Time
