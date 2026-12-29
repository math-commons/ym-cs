import SignedFiveRotate
/-! A one-slice free seam and a linear placement of all occupied intervals. -/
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


variable {ι : Type} {S A B : Finset ι} {u : ι → ℕ} {w s d y a b n j : ℕ}

theorem rotate_row (p : ∀ i ∈ S, u i < s) (v : w*S.card < s) :
    ∃ j ≤ s, FitsRow S (fun i => turnAt s j (u i)) w (s-1) := by
  obtain ⟨j,g,b,t⟩ := first_min s (score S u w s)
  refine ⟨j,g,fun y h => ?_⟩
  have y₀ : y < s := by omega
  by_cases q : j+y ≤ s
  · have m := Nat.mul_le_mul_left w (direct_suffix S u s j y)
    have r := b _ q
    have k := congrArg (w * ·) (partition_size S u (j+y))
    rw [Nat.mul_add] at m k
    unfold score at r
    omega
  have m := Nat.mul_le_mul_left w (wrapped_suffix (j:=j) g p (by omega) y₀)
  rw [Nat.mul_add] at m
  have r := t (j+y-s) (by omega)
  unfold score at r
  omega

lemma FitsRow.capacity (v : FitsRow S u w d) : w*S.card ≤ d := by
  have h := v 0 (Nat.zero_le _)
  simpa [late] using h

lemma FitsRow.in_bounds (v : FitsRow S u w d) (b : 0 < w) (a : ι) (e : a ∈ S) :
    u a + w ≤ d := by
  have p := v (min (u a) d) (min_le_right _ _)
  have t : (late S u (min (u a) d)).Nonempty :=
    ⟨a,mem_filter.mpr ⟨e,min_le_left _ _⟩⟩
  have h := Nat.le_mul_of_pos_right w (card_pos.mpr t)
  omega

end YMCS.Marked.Shell.LocalPhase
end
