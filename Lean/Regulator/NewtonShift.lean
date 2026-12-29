import NewtonWilson
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

open Bridge.Chart ObservationGrid
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
variable {l : ℕ+} {K : ℤ} {X₀ Y₀ Z : ℕ} {M : Shape}
variable {τ γ D V : ℝ} {p : Setup l τ K} {cen : ℝ → ℕ → Vacuum.Forest.LawIndex → ℂ}

def corrected (l : ℕ+) (K : ℤ) (w : ℝ → ℕ → ℝ) : Family :=
  fun F n i j m => observed l K F n i j m - Vacuum.Forest.count (dim m i j)*w F n

def SmallShift (w : ℝ → ℕ → ℝ) := ∃ H : ℝ, 0 < H ∧
  ∀ᶠ F in atTop, ∀ n, |w F n| * F^3 ≤ H

lemma corrected_axis (l : ℕ+) (K : ℤ) (f : 0 < F) (w : ℝ → ℕ → ℝ) (n i j : ℕ) :
    AxisTrace (corrected l K w F n i j) := by
  intro x
  have g := observed_axis l K f n i j
    (x + Vacuum.Forest.count (dim 1 i j)*w F n)
  obtain ⟨s,t,y⟩ := g
  refine ⟨s,t,fun m p => ?_⟩
  have e : Vacuum.Forest.count (dim m i j) = m*Vacuum.Forest.count (dim 1 i j) := by
    simpa using dim_size i j (by decide : 0 < 1) p
  simp only [corrected,e]
  rw [show observed l K F n i j m - m*Vacuum.Forest.count (dim 1 i j)*w F n - m*x =
    observed l K F n i j m - m*(x+Vacuum.Forest.count (dim 1 i j)*w F n) by ring]
  exact y m p

lemma corrected_cycle (l : ℕ+) (K : ℤ) (f : 0 < F) (w : ℝ → ℕ → ℝ)
    (n i j m : ℕ) (a : 0 < i) (b : 0 < j) (c : 0 < m) :
    corrected l K w F n i j m = corrected l K w F n m i j := by
  rw [corrected,corrected,observed_cycle _ _ f n i j m a b c,count_three,count_three]
  have q : ((Bridge.Chart.length m).val:ℝ)*(Bridge.Chart.length i).val*(Bridge.Chart.length j).val =
      ((Bridge.Chart.length j).val:ℝ)*(Bridge.Chart.length m).val*(Bridge.Chart.length i).val := by ring
  exact congrArg (fun x => observed l K F n m i j - x*w F n) q

end
end YMCS.Torus.ShortTrace
