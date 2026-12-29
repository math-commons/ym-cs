import PriceAll
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

theorem UniquePrices.simple (u : UniquePrices g k) (s : CanonicalPrices k) (p : 0 < g)
    (q : 0 < R) {S : Set Period} (e : S ⊆ sizes) : SimpleTest g k R S := by
  obtain ⟨f,h⟩ := s.has p
  intro L b
  refine ⟨change f R L,Metric.tendsto_nhds.mpr ?_⟩
  intro ε j
  by_contra bad
  have v : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨a,l,g⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually v)
  obtain ⟨φ,y,m,z,c,_⟩ := s _ p _ (fun i => (g i).2) l
  have w := l.comp m.tendsto_atTop
  have d (i) : 0 < (a ∘ φ) i := (g _).2
  have r := u _ _ h ⟨z,_,d,w,c⟩
  have t := c.probe_read d w q (e b)
  have x := (Metric.tendsto_nhds.mp t _ j).exists
  obtain ⟨i,n⟩ := x
  have a : change f R L = change y R L := by
    rw [change,change,r (e b),r (show refPeriod R ∈ sizes from fun _ => q)]
  exact (g (φ i)).1 (by rw [a]; exact n)

end
end YMCS.Torus.ObservationGrid
