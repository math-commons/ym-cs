import LoopTimeLaw
/-!
# An exactly reflection-equivariant sampling of closed positive-time histories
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

def symClock (G : Grid I) (j : I) (t : ℝ) :=
  if t < 0 then -(G.round j (-t)) else G.round j t

@[simp] lemma symClock_zero (G : Grid I) (j : I) : G.symClock j 0 = 0 := by
  simp [symClock,round]

@[simp] lemma symClock_neg (G : Grid I) (j : I) (t : ℝ) :
    G.symClock j (-t) = -G.symClock j t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [symClock,h,h.not_gt]
  · simp
  simp [symClock,h,h.not_gt]

lemma Grows.odd_at (d : G.Grows f) (t : ℝ) :
    G.At f (fun j => G.symClock j t) t := by
  by_cases h : t < 0
  · simp only [symClock,if_pos h]
    simpa only [neg_neg] using (d.rounded (fun _ => -t) tendsto_const_nhds).neg
  simp only [symClock,if_neg h]
  exact d.rounded _ tendsto_const_nhds

lemma Grows.odd_tracks (d : G.Grows f) (w : Tape ℝ) : G.Tracks f G.symClock w :=
  fun x _ => d.odd_at x.1

lemma Grows.front (d : G.Grows f) (q : ∀ x ∈ w, 0 ≤ x.1) :
    ∀ᶠ j in f, Front (G.box j) (retime (G.symClock j) w) := by
  induction w with
  | nil => exact Eventually.of_forall (fun _ _ h => by cases h)
  | cons x w ih =>
    have k : ∀ᶠ j in f, 0 ≤ G.symClock j x.1 ∧
        G.symClock j x.1 + G.symClock j x.1 < ((G.box j 2).val:ℤ) := by
      rcases (q x List.mem_cons_self).eq_or_lt with h|h
      · exact Eventually.of_forall fun j => by
          rw [← h,symClock_zero,zero_add]
          exact ⟨le_rfl,by exact_mod_cast (G.box j 2).pos⟩
      filter_upwards [(d.odd_at x.1).margin d h (at_zero _ _)] with j u
      simpa only [add_zero] using u 0 (by simp)
    filter_upwards [k,ih (fun y e => q y (List.mem_cons_of_mem _ e))] with j u v y s
    rcases List.mem_cons.mp s with rfl|t
    · exact u
    exact v y t

lemma HasLimit.kernel (a : G.HasLimit f l S) (x y : Tape ℝ) :
    Tendsto (fun j => pair (G.beta j) l (G.loops j)
      (retime (G.symClock j) x) (retime (G.symClock j) y)) f (𝓝 (S (reverse x ++ y))) := by
  refine (a.sample (a.grows.odd_tracks _)).congr fun j => ?_
  simp only [Grid.sample,pair,reverse,retime_append,retime_retime,symClock_neg]

lemma HasLimit.insert (a : G.HasLimit f l S) (i : ℕ) (x y : Tape ℝ) :
    Tendsto (fun j => pair (G.beta j) l (G.loops j)
      (put i (retime (G.symClock j) x)) (put i (retime (G.symClock j) y))) f
      (𝓝 (S (reverse (put i x) ++ put i y))) := by
  simpa only [put,retime_cons,symClock_zero] using a.kernel (put i x) (put i y)

end Grid

#print axioms Grid.symClock_zero
#print axioms Grid.symClock_neg
#print axioms Grid.Grows.odd_at
#print axioms Grid.Grows.odd_tracks
#print axioms Grid.Grows.front
#print axioms Grid.HasLimit.kernel
#print axioms Grid.HasLimit.insert

end YMCS.Torus.WilsonLoop.Time
