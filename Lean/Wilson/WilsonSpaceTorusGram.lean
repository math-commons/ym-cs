import WilsonSpaceTorusVectors
/-!
# The exact Gram formula for arbitrary windows and real thermal dates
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


include r

theorem probe_base (p n : ℕ) (s : Date) :
    probes u r (p,windows n,s) = packet φ (Nat.pair p n) s.val :=
  tendsto_nhds_unique (probe_limit u r (n:=fun _ => n) p s tendsto_const_nhds)
    tendsto_const_nhds

theorem probe_dense (n : ℕ) (s : Date) :
    packet φ n s.val ∈ Set.range (probes u r) := by
  refine ⟨((Nat.unpair n).1,windows (Nat.unpair n).2,s),?_⟩
  rw [probe_base,Nat.pair_unpair]

theorem probe_inner (p q : ℕ) (f g : Window) (s t : Date) :
    ⟪probes u r (p,f,s),probes u r (q,g,t)⟫_ℂ =
      R q p g f ((s.val+t.val)/2) - 1 := by
  obtain ⟨m,d⟩ := approximate f
  obtain ⟨n,e⟩ := approximate g
  have y := (probe_limit u r p s d).inner (𝕜:=ℂ) (probe_limit u r q t e)
  have w : (s.val+t.val)/2 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith [s.2.1,t.2.1],by linarith [s.2.2,t.2.2]⟩
  refine tendsto_nhds_unique y ?_
  simp_rw [r.packet_pair s.2 t.2,shelf_label]
  exact ((u.continuous_tests _ _ w).continuousAt.tendsto.comp (e.prodMk_nhds d)).sub_const _

theorem probes_total : Dense (Submodule.span ℂ (Set.range (probes u r)) : Set E) := by
  refine r.cyclic _ zero_zone ?_
  intro p
  apply tends_position.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num))] with t h
  exact probe_dense u r p ⟨t,h⟩

#print axioms probe_base
#print axioms probe_dense
#print axioms probe_inner
#print axioms probes_total
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
