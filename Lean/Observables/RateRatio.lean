import RateEndpoints

/-!
# Comparing volumes after two independent finite rescalings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

def Far (φ : Filter α) (G H : α → Mesh 1) :=
  Tendsto (fun i => volumeAt (G i)/volumeAt (H i)) φ (𝓝 0)

lemma far_of_outgrows (v : Outgrows φ L T) (g : Scale φ G L) (w : Scale φ H T) :
    Far φ G H := by
  have p : Tendsto (fun i => volumeAt (H i)/volumeAt (G i)) φ atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n,h⟩ := exists_nat_gt (max b 0)
    have u := Nat.cast_pos (α:=ℝ) |>.mp ((le_max_right _ _).trans_lt h)
    filter_upwards [v.volume (g.longer u).1 w] with i a
    rw [← Five.Exterior.Counts.Crossover.longer_volume (G i) u] at h
    exact ((le_max_left _ _).trans_lt h).le.trans
      (div_le_div_of_nonneg_right a.le (volume_pos _).le)
  simpa only [Far,Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp p

lemma Far.shift (v : Far φ G H) (x : Peer φ G G₁ L₁ p) (y : Peer φ H H₁ T₁ q)
    (u : 0 < q) : Far φ G₁ H₁ := by
  have t := (x.2.2.div y.2.2 u.ne').mul v
  rw [mul_zero] at t
  refine t.congr fun i => ?_
  have a := volume_pos (G i)
  have b := volume_pos (H i)
  have c := volume_pos (H₁ i)
  simp only [Pi.div_apply]
  field_simp

lemma Far.less (v : Far φ G H) : ∀ᶠ i in φ, volumeAt (G i) < volumeAt (H i) := by
  unfold Far at v
  filter_upwards [v.eventually (gt_mem_nhds zero_lt_one)] with i e
  exact (div_lt_one (volume_pos _)).mp e

theorem cases_volume (g : Scale (↑V) G L) (w : Scale (↑V) H T)
    (e : ∀ᶠ i in (V:Filter α), (H i).a = (G i).a) :
    Far (↑V) G H ∨ Far (↑V) H G ∨ ∃ L z, Scale (↑V) G L ∧ Peer (↑V) G H L z := by
  rcases relative_cases g w e with p|p|⟨K,p⟩
  · exact .inl (far_of_outgrows p g w)
  · exact .inr (.inl (far_of_outgrows p w g))
  obtain ⟨z,y⟩ := p.peer
  exact .inr (.inr ⟨K,z,p.1,y⟩)

#print axioms far_of_outgrows
#print axioms Far.shift
#print axioms Far.less
#print axioms cases_volume

end YMCS.Marked.Corner.Clover.Rate
