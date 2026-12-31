import JetExcess
import JetMeanTail

/-!
# Exact even shells in the two scalar updates
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))

include row in
theorem inherited_order (i : Fin n) (m : α →₀ ℕ)
    (h : LocalTag.series V (twice P s) j tag volume i v m ≠ 0) :
    2 ≤ highOrder V m ∧ Even (highOrder V m) := by
  have hx := (TagStep.at_tag j {i} i).mpr (mem_singleton_self _)
  unfold LocalTag.series LinearTag.one LinearTag.value at h
  split at h
  next y =>
    rw [← WilsonLoop.Marked.High.jet_eq V P s volume Slice.triple_dim row hx] at h
    have e := Nat.not_odd_iff_even.mp (fun k =>
      (right_ne_zero_of_mul h) (odd_zero V P s volume Slice.triple_dim row hx m k))
    have u : LinearTag.count tag m ≤ highOrder V m := by
      unfold LinearTag.count highOrder Finsupp.sum
      apply sum_le_sum
      intro a _
      split
      · omega
      exact Nat.le_mul_of_pos_left _ (V.pos a)
    exact ⟨by obtain ⟨b,c⟩ := e; omega,e⟩
  contradiction

section
variable {X : Type} (d : X → ℕ) (f : X → ℂ)
def prefixAt (N : ℕ) := ∑' m, if d m < N then f m else 0
def shell (N : ℕ) := ∑' m, if d m = N then f m else 0

def Bands (b : ℕ) (L : ℕ → ℂ) (A : ℕ → ℂ) :=
  L b = 0 ∧ L (b+2) = A b ∧ L (b+4) = A b + A (b+2) ∧
    ∀ n, Odd n → A n = 0

lemma tsum_zero_of {v : X → ℂ} (h : ∀ x, v x = 0) : ∑' x, v x = 0 := by
  simp [h]

theorem bands {b : ℕ} (eb : Even b) (sf : Summable f)
    (keep : ∀ m, f m ≠ 0 → b ≤ d m ∧ Even (d m)) :
    Bands b (prefixAt d f) (shell d f) := by
  have t (m) (h : f m ≠ 0) : ∃ k, d m = b + 2*k := by
    obtain ⟨u,⟨a,e⟩⟩ := keep m h
    obtain ⟨c,g⟩ := eb
    exact ⟨a-c,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold prefixAt
    apply tsum_zero_of
    intro m
    split
    · by_contra h
      exact (not_lt.mpr (keep m h).1) (by assumption)
    rfl
  · apply tsum_congr
    intro m
    by_cases r : f m = 0
    · simp [r]
    obtain ⟨k,y⟩ := t m r
    split_ifs <;> first | rfl | omega
  · have w (N : ℕ) : Summable fun m => if d m = N then f m else 0 := by
      apply Summable.of_norm_bounded sf.norm
      intro m
      split <;> simp
    rw [shell,shell,← (w b).tsum_add (w (b+2))]
    apply tsum_congr
    intro m
    by_cases r : f m = 0
    · simp [r]
    obtain ⟨k,y⟩ := t m r
    split_ifs <;> first | simp only [zero_add,add_zero] <;> done | omega
  intro n hn
  unfold shell
  apply tsum_zero_of
  intro m
  split
  next h =>
    by_contra a
    exact Nat.not_odd_iff_even.mpr (keep m a).2 (h.symm ▸ hn)
  rfl

end
#print axioms inherited_order
#print axioms bands
end YMCS.Curvature.Jet
end
