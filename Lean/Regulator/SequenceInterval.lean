import SequenceFee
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

lemma inside_interval (q : 0 < g) (k : ℤ) (r : Mesh R)
    {C : ℝ} (b : logTrace g k r ≤ C) :
    exp (-C) ≤ (partition g k r).re ∧ (partition g k r).re ≤ exp C := by
  have h : 0 < (partition g k r).re := by
    rw [subtract_log (positive_trace k) q,Complex.ofReal_re]
    exact exp_pos _
  obtain ⟨x,y⟩ := abs_le.mp b
  rw [← Real.le_log_iff_exp_le h,← Real.log_le_iff_le_exp h]
  exact ⟨x,y⟩

def LocalControl (k : ℤ) :=
  ∀ {R g : ℝ}, 0 < R → 0 < g → ∀ L ∈ sizes, ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ r in approach (thermalNode (R := R)) L,
      c ≤ (partition g k r).re ∧ (partition g k r).re ≤ C

theorem CompactPrices.control (p : CompactPrices k) : LocalControl k := by
  intro R g hR q L h
  obtain ⟨C,w⟩ := p.bounded hR q h
  exact ⟨_,_,exp_pos (-C),w.mono fun r u => inside_interval q k r u⟩

lemma LocalControl.lower (p : LocalControl k) (hR : 0 < R) (q : 0 < g)
    (L : Period) (h : L ∈ sizes) :
    ∃ c > 0, ∀ᶠ r in approach (thermalNode (R := R)) L, c ≤ (partition g k r).re := by
  obtain ⟨c,_,w,t⟩ := p hR q L h
  exact ⟨c,w,t.mono fun _ e => e.1⟩

end
end YMCS.Torus.ObservationGrid
