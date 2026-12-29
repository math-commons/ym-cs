import MarkedSides

/-!
# Determine the possible bases on every line through the grid of side lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

def Grid (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (L U T X Y : α → ℕ)
    (A : Fin d → ℝ≥0) :=
  ∀ (i : Side φ L U T) (j : Side φ L U X) (k : Side φ L U Y),
    Tendsto (fun a => sheet l (G a) (i.len a) (j.len a) (k.len a)) φ
      (𝓝 (curve A (i.rate*j.rate*k.rate)))

lemma Tracks.grid (g : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space (↑V) L U T) (x : Space (↑V) L U X) (y : Space (↑V) L U Y) :
    Grid (↑V) G l L U T X Y A :=
  fun i j k => g.law w p t.1 x.1 y.1 i.fits.1 j.fits.1 k.fits.1 i.ratio j.ratio k.ratio

lemma Grid.turn (a : Grid φ G l L U T X Y A) :
    Grid φ G l L U X Y T A := by
  intro j k i
  rw [mul_comm _ i.rate,← mul_assoc]
  exact (a i j k).congr fun _ => cyclic ..

theorem Grid.column (a : Grid (↑V) G l L U T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space (↑V) L U T) (j : Side (↑V) L U X) (k : Side (↑V) L U Y) :
    ∃ B : Fin d → ℝ≥0, Tracks (↑V) G l T j.len k.len B ∧
      ∀ n : ℕ, 0 < n → heat B n = curve A ((j.rate*k.rate)*n) := by
  obtain ⟨B,_,h⟩ := extract w p t.1 j.len k.len
  refine ⟨B,h,?_⟩
  intro n b
  have r := a ⟨_,_,t.multiple b,ratio_mul w t.1 b⟩ j k
  rw [show (j.rate*k.rate)*(n:ℝ) = n*j.rate*k.rate by ring]
  exact tendsto_nhds_unique (h.line w p t.1 j.fits.1 k.fits.1 b) r

#print axioms Tracks.grid
#print axioms Grid.turn
#print axioms Grid.column

end YMCS.Five.Exterior.Counts.Crossover
