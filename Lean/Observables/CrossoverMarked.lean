import CrossoverProbe

/-!
# All relative scales of a positive insertion have one common marked profile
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

lemma Grid.lines (g : Grid (↑V) G l L U T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space (↑V) L U T) (a : Probe (↑V) G l L U W C) :
    Lines (↑V) (bases A) (d*(2*C))
      (@Side.rate α (↑V) L U T) (@Side.rate α (↑V) L U X) (@Side.rate α (↑V) L U Y)
      (fun i j k => markAt l G W i.len j.len k.len) := by
  intro j k
  obtain ⟨B,u,b⟩ := g.column w p t j k
  obtain ⟨c,e,h⟩ := u.mark w p t j.fits.1 k.fits.1 a.small
    (a.anchor_bound w p j.fits.1 k.fits.1)
  obtain ⟨r,m,y⟩ := relabel (mul_pos j.ratio.1 k.ratio.1) b e
  refine ⟨r,m,?_⟩
  intro i
  rw [mul_assoc,mul_comm i.rate,y _ i.ratio.1]
  exact h _ _ i.fits i.ratio

theorem Grid.marked (g : Grid (↑V) G l L U T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space (↑V) L U T) (x : Space (↑V) L U X) (y : Space (↑V) L U Y)
    (a : Probe (↑V) G l L U W C) :
    ∃ c, BoundedOn (bases A) (d*(2*C)) c ∧
      ∀ (i : Side (↑V) L U T) (j : Side (↑V) L U X) (k : Side (↑V) L U Y),
      Tendsto (markAt l G W i.len j.len k.len) (↑V)
        (𝓝 (series (bases A) c (i.rate*j.rate*k.rate))) := by
  refine all_directions (φ:=(V:Filter α)) (C:=d*(2*C)) (S:=bases A)
    (κ:=@Side.rate α (↑V) L U T) (τ:=@Side.rate α (↑V) L U X)
    (υ:=@Side.rate α (↑V) L U Y) (R:=fun i j k => markAt l G W i.len j.len k.len)
    (bases_pos A) (t.unbounded w) (x.unbounded w) (y.unbounded w) (g.lines w p t a) ?_ ?_
  · intro k i
    obtain ⟨c,r,q⟩ := g.turn.lines w p x a.spin.spin k i
    exact ⟨c,r,fun j => (q j).congr' ((a.rotate i.len j.len k.len).trans
      (a.spin.rotate k.len i.len j.len)).symm⟩
  intro i j
  obtain ⟨c,r,q⟩ := g.turn.turn.lines w p y a.spin i j
  exact ⟨c,r,fun k => (q k).congr' (a.rotate i.len j.len k.len).symm⟩

#print axioms Grid.lines
#print axioms Grid.marked

end YMCS.Five.Exterior.Counts.Crossover
