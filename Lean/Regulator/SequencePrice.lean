import SequencePaid
import SequenceRatio
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

open ShortTrace
variable {w : ℕ → ℝ}

def delivered (a w : ℕ → ℝ) (g : ℝ) (k : ℤ) (x : ℕ × Shape) :=
  normalized (beta g (a x.1)) k (w x.1) x.2

lemma Ready.limit (y : Ready l a g k u n B w) (hl : 2 ≤ l.val)
    (q : 0 < g) (v : Tendsto a atTop (𝓝[>] 0)) (p : ∀ i, 0 < a i)
    (h : L ∈ sizes) : Settles (boxes a L) (delivered a w g k) := by
  letI := boxes_hit v h
  have t := grows p L
  have c : Testing l (n ∘ Prod.fst)
      (adjusted (fun x : ℕ × Shape => beta g (a x.1)) k (w ∘ Prod.fst)) (boxes a L) := by
    intro j M
    obtain ⟨z,f⟩ := y.2 j M
    exact ⟨z,f.comp t⟩
  have b : ∀ᶠ x : ℕ × Shape in boxes a L, 0 ≤ beta g (a x.1) :=
    Eventually.of_forall fun x => (div_pos (by norm_num) (mul_pos (p x.1) q)).le
  have e := y.1.1
  exact c.any hl (y.1.2.2.1.comp t) b (y.1.measures p q L)
    (fun i => mul_pos (h i) (by positivity))

end
end YMCS.Torus.ObservationGrid
