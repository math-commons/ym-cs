import CrossoverEnd

/-!
# Every thermal rank surviving the fixed-mesh limit contributes to the constant part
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

open InfiniteBox
open InfiniteBox.Frozen (FixedRank)
open InfiniteBox.Selected (Model)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r N : ℕ}

lemma base_lower (a : Scale (↑V) G L) (p : Clover.Domain l d σ)
    (h : Model l r N F ψ R₀) (b : FixedRank (↑V) G l s)
    (u : Tendsto (fun i => bulkWeight l (G i)) (↑V) (𝓝 z)) : (s:ℝ) ≤ z := by
  obtain ⟨_,w,_⟩ := a.window p
  obtain ⟨m,D,_,_,_,_,_,y⟩ := Clover.window_passage w p h (V₀:=V) le_rfl
  rw [← y.fixed.unique b,← tendsto_nhds_unique y.partition u]
  exact y.range.1

theorem Scale.profile_rank (a : Scale (↑V) G L) (p : Clover.Domain l d σ)
    (h : Model l r N F ψ R₀) (b : FixedRank (↑V) G l s) :
    ∃ A : Fin d → ℝ≥0, ListBound A ∧ Tracks (↑V) G l (count G 2) (count G 0) (count G 1) A ∧
      s ≤ countOne A ∧ ∀ H z, Peer (↑V) G H L z → 0 < z ∧
        Tendsto (fun i => bulkWeight l (H i)) (↑V) (𝓝 (curve A z)) := by
  obtain ⟨A,e,t,u⟩ := a.profile p
  refine ⟨A,e,t,?_,u⟩
  suffices (s:ℝ) ≤ countOne A by exact_mod_cast this
  apply ge_of_tendsto e.end_value
  filter_upwards [eventually_gt_atTop 0] with n q
  have w := a.longer q
  have z := (u _ _ w).2
  rw [curve_heat] at z
  exact base_lower w.1 p h b z

theorem Scale.single (a : Scale φ G L) (p : Clover.Domain l d σ)
    (h : Model l r N F ψ R₀) (b : FixedRank φ G l s) (e : d = s+1)
    (c : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 f)) (v : Peer φ G H L z) :
    Tendsto (fun i => bulkWeight l (H i)) φ (𝓝 (s + (f - s) ^ z)) := by
  rw [tendsto_iff_ultrafilter]
  intro V i
  obtain ⟨A,_,_,t,u⟩ := (a.refine i).profile_rank p h (b.filter_mono i)
  have y := tendsto_nhds_unique (u _ _ (a.self.refine i)).2 (c.mono_left i)
  have g := (u _ _ (v.refine i)).2
  rwa [curve_single e t z,y] at g

#print axioms base_lower
#print axioms Scale.profile_rank
#print axioms Scale.single

end YMCS.Five.Exterior.Counts.Crossover
