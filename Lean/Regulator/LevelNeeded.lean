import LevelRatio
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

theorem UniquePrices.thermal (m : UniquePrices g k) (s : CanonicalPrices k)
    (p : 0 < g) (r : 0 < t) (j : 0 < x) (u : 0 < y)
    {A : ℝ → Shape} (e : Follows A (cell t x y)) (v : Candidate g k f) :
    Tendsto (fun a => ObservationGrid.thermal g k (A a) a) (𝓝[>] 0)
      (𝓝 (thermalValue f t x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε l
  by_contra bad
  have z : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,b,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually z)
  obtain ⟨φ,Y,n,d,c,_⟩ := s _ p _ (fun i => (h i).2) b
  have w := b.comp n.tendsto_atTop
  have o (i) : 0 < (a ∘ φ) i := (h _).2
  have E := m _ _ v ⟨d,_,o,w,c⟩
  have B : thermalValue f t x y = thermalValue Y t x y := by
    rw [thermalValue,thermalValue,E (cell_live r j u),E (cell_live (by positivity : 0 < 2*t) j u)]
  obtain ⟨i,i₁⟩ := (Metric.tendsto_nhds.mp (c.ratio o w p r j u e) ε l).exists
  exact (h (φ i)).1 (by rw [B]; exact i₁)

end
end YMCS.Torus.ObservationGrid
