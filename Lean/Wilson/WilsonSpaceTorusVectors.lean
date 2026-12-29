import WilsonSpaceTorusMetric
/-!
# Real thermal probe vectors at every continuous spatial window
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]


abbrev Date := ↥(Set.Ioo (0:ℝ) 1)
abbrev Probe := ℕ × Window × Date

theorem approximate (f : Window) :
    ∃ n : ℕ → ℕ, Tendsto (fun i => windows (n i)) atTop (𝓝 f) := by
  have d : DenseRange windows := TopologicalSpace.denseRange_denseSeq Window
  obtain ⟨v,a,h⟩ := mem_closure_iff_seq_limit.mp (d f)
  choose n m using a
  exact ⟨n,h.congr (fun i => (m i).symm)⟩

include r

theorem packet_converges (p : ℕ) (f : Window) (s : Date) :
    ∃ x : E, ∀ n : ℕ → ℕ, Tendsto (fun i => windows (n i)) atTop (𝓝 f) →
      Tendsto (fun i => packet φ (Nat.pair p (n i)) s.val) atTop (𝓝 x) := by
  obtain ⟨n,d⟩ := approximate f
  have h := (u.distance_cont p s.2).continuousAt (x:=(f,f))
  have e : CauchySeq (fun i => packet φ (Nat.pair p (n i)) s.val) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    simp_rw [stock_dist u r _ _ _ s.2]
    simpa only [Function.comp_def,responseDist_refl] using
      h.tendsto.comp ((d.comp tendsto_fst).prodMk_nhds (d.comp tendsto_snd))
  obtain ⟨x,v⟩ := cauchySeq_tendsto_of_complete e
  refine ⟨x,?_⟩
  intro m w
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have l : Tendsto (fun i => dist (packet φ (Nat.pair p (m i)) s.val)
      (packet φ (Nat.pair p (n i)) s.val)) atTop (𝓝 0) := by
    simp_rw [stock_dist u r _ _ _ s.2]
    simpa only [Function.comp_def,responseDist_refl] using h.tendsto.comp (w.prodMk_nhds d)
  have y := l.add (tendsto_iff_dist_tendsto_zero.mp v)
  rw [zero_add] at y
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) y

def probes (p : Probe) := (packet_converges u r p.1 p.2.1 p.2.2).choose

theorem probe_limit {f : Window} {n : ℕ → ℕ} (p : ℕ) (s : Date)
    (m : Tendsto (fun i => windows (n i)) atTop (𝓝 f)) :
    Tendsto (fun i => packet φ (Nat.pair p (n i)) s.val) atTop
      (𝓝 (probes u r (p,f,s))) :=
  (packet_converges u r p f s).choose_spec n m

#print axioms approximate
#print axioms packet_converges
#print axioms probe_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
