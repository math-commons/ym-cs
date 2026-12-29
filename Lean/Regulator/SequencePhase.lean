import SequenceExtract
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

def power (l : ℕ+) (x : ℝ) := ⌊-log x/log l.val⌋₊
def factor (l : ℕ+) (x : ℝ) := -log x-power l x * log l.val

lemma range_factor (w : 0 < log l.val) {x : ℝ} (p : 0 ≤ -log x) :
    factor l x ∈ Set.Icc 0 (log l.val) := by
  have a := (le_div_iff₀ w).mp (Nat.floor_le (div_nonneg p w.le))
  have b := (div_lt_iff₀ w).mp (Nat.lt_floor_add_one (-log x/log l.val))
  simp only [Set.mem_Icc,factor,power]
  constructor <;> linarith

lemma take_phase (hl : 2 ≤ l.val) (v : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (b : ℝ), StrictMono φ ∧
      Tendsto (fun i => power l (a (φ i))) atTop atTop ∧
      Tendsto (fun i => factor l (a (φ i))) atTop (𝓝 b) := by
  have w := log_pos (show 1 < (l.val:ℝ) by exact_mod_cast hl)
  have z := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp v
  have h : ∀ᶠ i in atTop, factor l (a i) ∈ Set.Icc 0 (log l.val) :=
    (z.eventually (eventually_ge_atTop 0)).mono fun i x => range_factor w x
  obtain ⟨b,_,φ,t,r⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨φ,b,t,(tendsto_nat_floor_atTop.comp (z.atTop_div_const w)).comp t.tendsto_atTop,r⟩

end
end YMCS.Torus.ObservationGrid
