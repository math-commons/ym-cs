import CrossoverErrors

/-!
# Extract one list of limiting eigenvalue powers for every multiple of the time length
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

def level (l : ℕ) (w : Mesh 1) (t x y i : ℕ) :=
  weights (bareList l (beta 1 w.a) x y) t i

def Tracks (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (T X Y : α → ℕ) (A : Fin d → ℝ≥0) :=
  ∀ j : Fin d, Tendsto (fun i => level l (G i) (T i) (X i) (Y i) j) φ (𝓝 (A j:ℝ))

def ListBound (A : Fin d → ℝ≥0) := (∀ j, A j ≤ 1) ∧ (∀ j, j.val = 0 → A j = 1)

lemma valid_late (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits φ L U T) :
    ∀ᶠ i in φ, 0 ≤ beta 1 (G i).a ∧ 2 ≤ T i := by
  obtain ⟨_,v,z⟩ := p.adequate.exists
  obtain ⟨_,a⟩ := t
  filter_upwards [w.frame v z,a] with i f b
  obtain ⟨_,q,_⟩ := f.reach
  exact ⟨q.nn,q.floor.trans (by have := b.1; omega)⟩

theorem extract (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (X Y : α → ℕ) :
    ∃ A : Fin d → ℝ≥0, ListBound A ∧ Tracks (↑V) G l T X Y A := by
  have b : ∀ᶠ i in (V:Filter α), UnitList (level l (G i) (T i) (X i) (Y i)) :=
    (valid_late w p t).mono fun i a => valid (bare_valid l _ _ a.1) a.2
  have y (j : Fin d) : ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧
      Tendsto (fun i => level l (G i) (T i) (X i) (Y i) j) (↑V) (𝓝 r) := by
    exact isCompact_Icc.ultrafilter_le_nhds (V.map
      (fun i => level l (G i) (T i) (X i) (Y i) j))
      (le_principal_iff.mpr (b.mono fun i a =>
        ⟨a.nn _,(a.order (Nat.zero_le _)).trans_eq a.first⟩))
  choose A e r using y
  refine ⟨fun i => ⟨A i,(e i).1⟩,⟨fun j => NNReal.coe_le_coe.mp (e j).2,?_⟩,r⟩
  intro j a
  apply NNReal.coe_injective
  exact tendsto_nhds_unique (r j) (tendsto_const_nhds.congr'
    (b.mono fun i g => by rw [a]; exact g.first.symm))

#print axioms valid_late
#print axioms extract

end YMCS.Five.Exterior.Counts.Crossover
