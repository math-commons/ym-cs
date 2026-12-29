import SignedFivePrefix
import SignedFiveAllocation
/-! Construct an actual transfer decomposition of a periodic row after rotation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

theorem assemble (v : 0 < w) (p : Payable q k j w S u) (t : 0 < d)
    (g : Placed q S x) (h : FitsRow S (instant x) w d) : Built q k j w d S x u := by
  induction d using Nat.strong_induction_on generalizing S x with
  | h d ih =>
    obtain ⟨b,a,z,_,e,l⟩ := choose_cut (u:=instant x) v t h.capacity
    have c := (p.mono (show early S (instant x) b ⊆ S from filter_subset _ _)).prefix
      (g.less (filter_subset _ _)) a e l
    rcases z.eq_or_lt with y|y
    · subst b
      rwa [h.ends v] at c
    refine append_built a y c (ih (d-b) (by omega) (p.mono (filter_subset _ _))
      (by omega) (g.after b) ?_)
    rw [rewind_time]
    exact h.after z

theorem line_rate (v : 0 < w) (p : Payable q k (j+1) w S u) (b : Fund k q)
    (y : 0 < S.card) (e : 2*(w*S.card) ≤ lengthT q) (g : Placed q S x)
    (h : FitsRow S (instant x) w (lengthT q-1)) :
    readout (beta 1 q.a) k q.sides (line S x u) ≤ (q.a^j)^S.card := by
  have a : 2 ≤ lengthT q := q.counts 2
  obtain ⟨d,q₀⟩ := assemble v p (by omega) g h
  have t := q₀.signed b (s:=1) one_pos (by omega) (Nat.mul_pos v y) e
  exact t.trans (pow_le_pow_of_le_one (pow_pos q.pos _).le (pow_le_one₀ q.pos.le b.1)
    (Nat.le_mul_of_pos_left _ v))

end YMCS.Marked.Shell.LocalPhase
end
