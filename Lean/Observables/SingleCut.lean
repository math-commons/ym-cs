import SinglePopulation
import CutOperatorGrid

/-!
# A single positive panel test with unrestricted splitting of the low states
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

open Strip.Cutoff Slab.Integrated
variable {α w : ℕ → ℝ}

/-- Either the conditional groups directly control population loss, or the
operator estimate beats the measured heat entropy on this same square. -/
def Cut (α w : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (P : Period → ℝ) (R : ℝ) (r : ℕ) (δ : ℝ) :=
  BandShape α w g₂ k R 1 2 2 r δ ∨
  ∃ M : ℝ, ScoreShape α w g₂ k R 2 2 r M ∧
      exp ((entropy (fun t => box P R t 2 2) 1 - M)/2) ≤ δ

theorem Cut.captures (c : Cut α w g₂ k P R r δ)
    (f : Profile α w g₂ k P) (j : ∀ i, 0 < α i) (l : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g₂) (a : Candidate g₂ k P) (u : 0 < R) : Captures P r R δ := by
  obtain ⟨X,h⟩ := (unpriced q a u).lists two_pos two_pos
  refine ⟨X,h,?_⟩
  rcases c with b|⟨M,b,d⟩
  · exact b.population f j l u two_pos two_pos one_pos h
  have t := fraction_bound h (b.above f j l u two_pos two_pos h) one_pos
  rw [mul_one] at t
  exact t.trans d

theorem calibrated (o : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g₂ : ℝ, 0 < g₂ → ∀ k : ℤ,
      ∃ (P : Period → ℝ) (α : ℕ → ℝ), Candidate g₂ k P ∧ TrueLimit g₂ k P ∧
        (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧ Profile α (truePrice α g₂ k) g₂ k P ∧
        (∀ R, Nonempty (Tower α (truePrice α g₂ k) g₂ k R 2 2)) ∧
        ∀ R, 0 < R → Cut α (truePrice α g₂ k) g₂ k P R r δ → Result (Stress.rect P) r := by
  obtain ⟨ε,e,d⟩ := positive o
  refine ⟨r.factorial * ε,by positivity,fun g₂ q k => ?_⟩
  obtain ⟨P,α,a,b,j,l,f,t,_⟩ := calibrated_gap.{0} k q
  refine ⟨P,α,a,b,j,l,f,fun R => t R 2 2,fun R u c => ?_⟩
  have v := d.population a q u (c.captures f j l q a u)
  exact v.result (by
    rw [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]]
    exact unpriced q a one_pos)

theorem panel (o : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℕ,
      ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
        (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
        ∀ R, 0 < R → BandShape α (truePrice α 1 l) 1 l R 1 2 2 r δ →
          ThermalBound.Scalar l r ∧ InfiniteBox.Constructed l ∧
          (InfiniteBox.Survives l ↔ 0 < InfiniteBox.Elementary.score l) := by
  obtain ⟨ε,e,d⟩ := positive o
  refine ⟨r.factorial * ε,by positivity,fun l => ?_⟩
  obtain ⟨P,α,a,_,j,b,f,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,b,fun R => t R 2 2,fun R u c => ?_⟩
  have y : Cut α (truePrice α 1 l) 1 l P R r (r.factorial * ε) := Or.inl c
  have v := (AlongTime.Window.standard_iff a).mp
    (d.population a one_pos u (y.captures f j b one_pos a u))
  exact ⟨v,InfiniteBox.construct v,InfiniteBox.Elementary.three_iff v⟩

#print axioms Cut.captures
#print axioms calibrated
#print axioms panel

end YMCS.Five.Exterior.OneSquare
