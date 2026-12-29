import PriceEquivalent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def Padded (z : ℕ → ℝ) (X : ℕ → ℝ) :=
  (∀ j, 0 ≤ X j) ∧ Antitone X ∧ ∀ n : ℕ, 0 < n → HasSum (fun j => X j ^ n) (z n)

def pad (w : Fin m → ℝ) (j : ℕ) := if h : j < m then w ⟨j,h⟩ else 0

lemma pad_down {w : Fin m → ℝ} (a : ∀ j, 0 ≤ w j) (u : Antitone w) :
    Antitone (pad w) := by
  intro i j h
  unfold pad
  split_ifs with b c e
  · exact u h
  · omega
  · exact a _
  · exact le_rfl

lemma pad_sum (w : Fin m → ℝ) (h : 0 < n) :
    HasSum (fun j => pad w j ^ n) (∑ i, w i ^ n) := by
  have a (j : ℕ) (p : j ∉ range m) : pad w j ^ n = 0 := by
    simp [pad,show ¬ j < m from fun v => p (mem_range.mpr v),h.ne']
  have s : HasSum (fun j => pad w j ^ n) (∑ j ∈ range m, pad w j ^ n) :=
    hasSum_sum_of_ne_finset_zero a
  rw [← Fin.sum_univ_eq_sum_range] at s
  simpa only [pad,Fin.isLt,dif_pos,Fin.eta] using s

theorem PositiveSum.padded {z : ℕ → ℝ} (e : PositiveSum z) : ∃ X, Padded z X := by
  obtain ⟨α,a,W,w,h⟩ := e
  let d := (Fintype.equivFin α).symm
  let s := Tuple.sort (fun i => -W (d i))
  let P := fun i => W (d (s i))
  refine ⟨pad P,fun j => ?_,pad_down (fun _ => w _) ?_,fun n v => ?_⟩
  · unfold pad
    split
    · exact w _
    · exact le_rfl
  · intro i j t
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -W (d i)) t)
  · rw [h _ v,← Equiv.sum_comp d (fun i => W i ^ n),
      ← Equiv.sum_comp s (fun i => W (d i) ^ n)]
    exact pad_sum P v

end
end YMCS.Torus.ShortTrace
