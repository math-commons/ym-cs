import LevelProduct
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

theorem SimpleTest.agreement {S : Set Period}
    (z : SimpleTest g k R S) (m : S ⊆ sizes) (q : 0 < R)
    (x : Candidate g k f) (y : Candidate g k h) :
    Set.EqOn (relative f R) (relative h R) S := by
  intro L j
  obtain ⟨e,b⟩ := z _ j
  obtain ⟨_,_,t,i,u⟩ := x
  obtain ⟨_,_,t',i',u'⟩ := y
  have v := (tendsto_nhds_unique (u.probe_read t i q (m j)) (b.comp i)).trans
    (tendsto_nhds_unique (b.comp i') (u'.probe_read t' i' q (m j)))
  rw [read_change,read_change] at v
  exact exp_injective v

theorem SimpleTest.product (z : SimpleTest g k R (panels U V W))
    (p : 0 < g) (q : 0 < R) (u : Determines U) (v : Determines V) (w : Determines W) :
    UniquePrices g k := by
  intro f h x y
  have a := z.agreement (u.sizes v w) q x y
  have b := ((x.traced p).slide_by _).product ((y.traced p).slide_by _) u v w a
  apply x.1.identify y.1 q
  intro L l
  rw [read_change,read_change]
  exact congrArg exp (b l)

theorem sparse (s : CanonicalPrices k) (p : 0 < g) (q : 0 < R)
    (u : Determines U) (v : Determines V) (w : Determines W) :
    PartitionLimit k ↔ SimpleTest g k R (panels U V W) := by
  constructor
  · exact fun x => (x.unique p).simple s p q (u.sizes v w)
  intro h
  obtain ⟨f,z⟩ := s.has p
  exact ((h.product p q u v w).true_limit s p z).partition p

end
end YMCS.Torus.ObservationGrid
