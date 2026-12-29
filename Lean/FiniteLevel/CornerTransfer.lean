import CornerMeasure
/-!
# A frequent signed comparison at one radius suffices with either choice of cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

lemma Measures.closed (m : Measures G F L) (h : 0 < L)
    (p : ∃ᶠ j in atTop, Three (G j) L C) : Three F L C :=
  ⟨le_of_tendsto_of_frequently (m 1 1 1 one_pos one_pos one_pos) (p.mono fun _ k => k.1),
   le_of_tendsto_of_frequently (m 1 1 L one_pos one_pos h) (p.mono fun _ k => k.2.1),
   le_of_tendsto_of_frequently (m 1 L L one_pos h h) (p.mono fun _ k => k.2.2)⟩

lemma Measures.late (m : Measures G F L) (h : 0 < L) (p : Three F L C) (e : C < z) :
    ∀ᶠ j in atTop, Three (G j) L z := by
  filter_upwards [(m 1 1 1 one_pos one_pos one_pos).eventually_lt_const (p.1.trans_lt e),
    (m 1 1 L one_pos one_pos h).eventually_lt_const (p.2.1.trans_lt e),
    (m 1 L L one_pos h h).eventually_lt_const (p.2.2.trans_lt e)] with _ a b c
  exact ⟨a.le,b.le,c.le⟩

def threshold (r : ℕ) := (r:ℝ)+1/8

def Win (B : Schedule) (l r L : ℕ) :=
  (∃ᶠ j in atTop, Compare (whole B l j) L (threshold r)) ∨
  (∃ᶠ j in atTop, Compare (cut B l j) L (threshold r))

lemma aspect_pos (r : ℕ) : 0 < aspect r :=
  Nat.mul_pos (by unfold widthAt; omega) (sized r).pos

theorem Win.scalar (g : Win B l r L) (o : 0 < r) (u : aspect r ≤ L) (e : Even B.H) :
    ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have h := (aspect_pos r).trans_le u
  have q : 0 < threshold r := by unfold threshold; positivity
  have v := measure B p h
  have w : Three (sample (relative P B.R) B.R) L (threshold r) := by
    rcases g with g | g
    · refine v.closed h ?_
      exact (g.and_eventually (finite_iff (Plateau.whole_positive B l) h q)).mono
        fun _ a => a.2.mp a.1
    refine (capped_measure B e p h).closed h ?_
    exact (g.and_eventually (finite_iff (Plateau.cut_positive B e l) h q)).mono
      fun _ a => a.2.mp a.1
  exact sufficient o u (v.late h w (by unfold threshold; linarith)).frequently

#print axioms Measures.closed
#print axioms Measures.late
#print axioms Win.scalar
end YMCS.Marked.FiniteLevel.Corner
