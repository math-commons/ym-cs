import SheetObserve
import SheetReach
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

/-- Small diameter on a single fixed stopping band, above a lower
bound on the depths. All physical mesh phases must be included. -/
def Narrow (l : ℕ+) (H : ℝ → ℕ → ℝ) (B ε : ℝ) (m : ℕ) :=
  ∀ F n G q, Reach l B m F n → Reach l B m G q → |H F n - H G q| ≤ ε

def Quiets (l : ℕ+) (H : ℝ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∃ m : ℕ, Narrow l H B ε m

def Recipe.testSheets (r : Recipe l τ k) (R : ℝ) :=
  ∀ t x y : ℝ, ShortTriple R t x y → Quiets l (r.observe R t x y)

lemma Quiets.choose {H : ℝ → ℕ → ℝ} (v : Quiets l H) :
    ∃ (J : ℕ → ℝ) (d : ℕ → ℕ), Tendsto J atTop atTop ∧ (∀ i, 0 < J i) ∧
      ∀ i, Narrow l H (J i) (1/((i:ℝ)+1)) (d i) := by
  have e (i : ℕ) := v (1/((i:ℝ)+1)) (by positivity) ((i:ℝ)+1)
  choose J a d b using e
  exact ⟨J,d,tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans
    (a i)) tendsto_natCast_atTop_atTop,fun i => lt_of_lt_of_le (by positivity) (a i),b⟩

end
end YMCS.Torus.ObservationGrid
