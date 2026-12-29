import AspectReverse

/-!
# Necessary and sufficient tests without a specified thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

theorem StableRank.energy (h : StableRank P) (V : Spectrum (Stress.rect P)) (u : 0 < R) :
    ∃ z, EnergySeries V z R := by
  obtain ⟨z,d,q,v⟩ := h
  exact ⟨z,UniformGround V q v u⟩

theorem energy_iff (V : Spectrum (Stress.rect P)) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < R) : (∃ z, EnergySeries V z R) ↔ StableRank P := by
  refine ⟨?_,fun h => h.energy V u⟩
  rintro ⟨_,s⟩
  exact (s.prices u p a).rank p a u

theorem series_iff (p : 0 < g) (a : Candidate g k P) (u : 0 < R) :
    series P R ↔ StableRank P := by
  refine ⟨series.rank p a u,fun h => ?_⟩
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  obtain ⟨_,e⟩ := h.energy V u
  exact e.prices u p a

theorem EnergySeries.clovers {P : Period → ℝ} {V : Spectrum (Stress.rect P)}
    (s : EnergySeries V z R) (a : Candidate 1 l P) (u : 0 < R) :
    ∃ d α, Ranked l d α := (s.prices u one_pos a).clovers a u

#print axioms StableRank.energy
#print axioms energy_iff
#print axioms series_iff
#print axioms EnergySeries.clovers

end YMCS.Five.Exterior.Slab.AlongTime
