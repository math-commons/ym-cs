import MarkedShort

/-!
# Extraction of bounded mode amplitudes using a common short reading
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

def Anchor (G : α → Mesh 1) (l : ℕ) (W : α → Torus.Bridge.Chart.Input → ℂ) (L X Y : α → ℕ) (i : α) (n : ℕ) :=
  Dominance.reads (beta 1 (G i).a) l (W i) (X i) (Y i) (2*L i+n)

def ApproxTable (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (W : α → Torus.Bridge.Chart.Input → ℂ)
    (L X Y : α → ℕ) (c : α → Fin d → ℝ) :=
  ∀ᶠ i in φ, Approximates d (spectrum l (G i) (X i) (Y i)) (Anchor G l W L X Y i) (c i)

def Small (φ : Filter α) (W : α → Torus.Bridge.Chart.Input → ℂ) (L : α → ℕ) :=
  ∀ᶠ i in φ, ∃ r, Squared r (W i) ∧ 2*(r+1) < 2*L i

lemma get_chart (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (a : Small φ W L) (X Y : α → ℕ) :
    ∃ c : α → Fin d → ℝ, ApproxTable φ G l W L X Y c := by
  have y : ∀ i, ∃ c, (0 ≤ beta 1 (G i).a ∧ ∃ r, Squared r (W i) ∧ 2*(r+1) < 2*L i) →
      Approximates d (spectrum l (G i) (X i) (Y i)) (Anchor G l W L X Y i) c := by
    intro i
    by_cases h : 0 ≤ beta 1 (G i).a ∧ ∃ r, Squared r (W i) ∧ 2*(r+1) < 2*L i
    · obtain ⟨t,_,q,e⟩ := h
      obtain ⟨c,g⟩ := q.list t l (X i) (Y i) d e
      exact ⟨c,fun _ => g⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose c z using y
  refine ⟨c,?_⟩
  filter_upwards [valid_late w p (anchor w),a] with i b e
  exact z i ⟨b.1,e⟩

lemma ApproxTable.limit (a : ApproxTable (↑V) G l W L X Y c₀)
    (b : ∀ᶠ i in (V:Filter α), Anchor G l W L X Y i 0 ≤ C) :
    ∃ c : Fin d → ℝ, (∀ j, c j ∈ Set.Icc (0:ℝ) C) ∧
      ∀ j, Tendsto (fun i => c₀ i j) (↑V) (𝓝 (c j)) := by
  apply Dominance.extract_weights
  filter_upwards [a,b] with i h g j
  exact ⟨(h.1 j).1,(h.1 j).2.trans g⟩

#print axioms get_chart
#print axioms ApproxTable.limit

end YMCS.Five.Exterior.Counts.Crossover
