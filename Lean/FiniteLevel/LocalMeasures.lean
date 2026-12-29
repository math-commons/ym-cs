import LocalStencil
/-!
# Both signed readings on the same even grid with the same admissibility factor
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
def one (l : ℕ) (P : Plan m) (o : Observation 1 (slots m)) :=
  ‖MomentCap.measured l (8*m) P.labels (first o)‖

def eight (l : ℕ) (P : Plan m) (o : Observation 1 (slots m)) :=
  ‖MomentCap.measured l (8*m) (labels P) o‖

variable {O : ℕ → Observation 1 (slots m)}

theorem one_limit (l : ℕ) (v : Valid P) (f : Free.Fits P c)
    (t : CapSignal.tracks (points P c) O) :
    Tendsto (one l P ∘ O) atTop (𝓝 (target l c P)) := by
  have h := restrict_tracks t
  have u : location P (Free.cube c) ∈ separated m := (f.inside v).clear
  exact (MomentCap.continuum one_pos (l:ℤ) (by omega : m ≤ 8*m) P.labels u
    (Eventually.of_forall h.1) h.2).norm

theorem eight_limit (l : ℕ) (v : Valid P) (f : Free.Fits P c)
    (t : CapSignal.tracks (points P c) O) :
    Tendsto (eight l P ∘ O) atTop (𝓝 (copies l c P)) :=
  (MomentCap.continuum one_pos (l:ℤ) (count m).le (labels P) (separated_all v f)
    (Eventually.of_forall t.1) t.2).norm

def passes (l n : ℕ) (c : Free.Span) (P : Plan m) :=
  ∃ O : ℕ → Observation 1 (slots m), CapSignal.tracks (points P c) O ∧
    ∃ᶠ j in atTop, (n:ℝ) < one l P (O j) ∧
      eight l P (O j) < ((1 + slack n) * one l P (O j))^8

theorem passes.limit (v : Valid P) (f : Free.Fits P c) (q : passes l n c P) :
    (n:ℝ) ≤ target l c P ∧ copies l c P ≤ ((1+slack n)*target l c P)^8 := by
  obtain ⟨O,t,a⟩ := q
  have u := one_limit l v f t
  have y := eight_limit l v f t
  exact ⟨le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds u
      (a.mono fun _ x => x.1.le),
    le_of_tendsto_of_tendsto_of_frequently y ((u.const_mul (1+slack n)).pow 8)
      (a.mono fun _ x => x.2.le)⟩

#print axioms one_limit
#print axioms eight_limit
#print axioms passes.limit

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
