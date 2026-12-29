import OrbitShape
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

def QuietsByBand (l : ℕ+) (H : ℝ → ℝ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∃ m : ℕ, Narrow l (H B) B ε m

lemma quiet_by_band {H : ℝ → ℝ → ℕ → ℝ} {G : ℝ → ℕ → ℝ}
    (v : ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val →
      ∀ n, |H B F n-G F n| ≤ ε) : QuietsByBand l H ↔ Quiets l G := by
  constructor <;> intro w ε p C
  all_goals
    have y : 0 < ε/3 := by positivity
    obtain ⟨B,u⟩ := eventually_atTop.mp (v (ε/3) y)
    obtain ⟨D,g,n,i⟩ := w _ y (max B C)
    refine ⟨D,(le_max_right _ _).trans g,n,?_⟩
    intro F j X k a b
    have h := u D ((le_max_left _ _).trans g)
    have s := abs_le.mp (h F a.1 a.2.1 j)
    have t := abs_le.mp (h X b.1 b.2.1 k)
    have r := abs_le.mp (i _ _ _ _ a b)
    rw [abs_le]
    constructor <;> linarith only [s,t,r]

end
end YMCS.Torus.ObservationGrid
