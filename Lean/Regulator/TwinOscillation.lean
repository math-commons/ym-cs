import SheetBoth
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

def NearReads (H G : ℝ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ F : ℝ in atTop, ∀ n, |H F n-G F n| ≤ ε

lemma NearReads.quiet {H G : ℝ → ℕ → ℝ}
    (h : NearReads H G) (v : Quiets l H) : Quiets l G := by
  intro ε x C
  have y : 0 < ε/3 := by positivity
  obtain ⟨B,w⟩ := eventually_atTop.mp (h (ε/3) y)
  obtain ⟨D,g,n,u⟩ := v _ y (max B C)
  refine ⟨D,(le_max_right _ _).trans g,n,?_⟩
  intro F i G' j a b
  have k := (le_max_left _ _).trans g
  have p := abs_le.mp (w F (k.trans a.1) i)
  have q := abs_le.mp (w G' (k.trans b.1) j)
  have r := abs_le.mp (u _ _ _ _ a b)
  rw [abs_le]
  constructor <;> linarith

lemma NearReads.iff {H G : ℝ → ℕ → ℝ}
    (h : NearReads H G) : Quiets l H ↔ Quiets l G := by
  have g : NearReads G H := by
    intro ε e
    filter_upwards [h ε e] with F i n
    rw [abs_sub_comm]
    exact i n
  exact ⟨h.quiet,g.quiet⟩

end
end YMCS.Torus.ObservationGrid
