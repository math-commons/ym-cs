import PriceReturn
import PriceNecessary
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

theorem TrueLimit.partition (u : TrueLimit g k f) (p : 0 < g) :
    PartitionLimit k := by
  intro R t s q
  let F := fun L => (change (f ∘ magnify g t) R L : ℂ)
  have h : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
      Tendsto (Torus.partition t k) (approach (thermalNode (R := R)) L) (𝓝 (F L)) :=
    fun L v => ⟨thermal_samples s L v,u.returned p q s v⟩
  exact ⟨F,⟨continuous_returns _ _ _ _ h,h⟩,fun _ _ => ⟨Complex.ofReal_im _,exp_pos _⟩⟩

theorem criterion (s : CanonicalPrices k) (p : 0 < g) (q : 0 < R) (e : 0 < b)
    {S : Set Period} (u : S ⊆ smallBoxes b) (v : smallBoxes b ⊆ closure S) :
    PartitionLimit k ↔ SimpleTest g k R S := by
  constructor
  · exact fun x => (x.unique p).simple s p q (fun _ h => (u h).1)
  intro h
  obtain ⟨f,z⟩ := s.has p
  exact ((h.unique p q e u v).true_limit s p z).partition p

theorem countable_test (s : CanonicalPrices k) (p : 0 < g) (q : 0 < R) (e : 0 < b) :
    ∃ S : Set Period, S.Countable ∧ S ⊆ smallBoxes b ∧ smallBoxes b ⊆ closure S ∧
      (PartitionLimit k ↔ SimpleTest g k R S) := by
  obtain ⟨S,t,u,v⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (smallBoxes b)).exists_countable_dense_subset
  exact ⟨S,u,t,v,criterion s p q e t v⟩

end
end YMCS.Torus.ObservationGrid
