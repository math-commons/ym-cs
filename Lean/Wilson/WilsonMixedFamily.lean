import WilsonMixedExtend
/-!
# Continuous complex kernels of all ordered pairs on the same refining subsequence
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}

variable (h : MixedData N₁ b k C θ f) {W : ℕ → ℕ → ℝ → ℂ} [NeBot f]


def AllMixed (N : I → Shape) (b : I → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (f : Filter I) (W : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ p q, MixLimit (span N) (mix N b k C p q) f (W p q)

variable (r : AllMixed N₁ b k C f W)
include h r

theorem AllMixed.continuous (p q : ℕ) :
    ContinuousOn (W p q) (Set.Ioo 0 1) := by
  intro t u
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  have d : 0 < ε/2 := by positivity
  obtain ⟨δ,v,g⟩ := h.close u d
  refine ⟨δ,v,?_⟩
  intro s w z
  rw [Real.dist_eq] at z
  rw [dist_comm]
  have a := (h p).prices.samples t
  have b₀ := (h p).prices.samples s
  have y := (r p q _ u _ a).dist (r p q _ w _ b₀)
  exact (le_of_tendsto y ((g s z p q _ _ a b₀).mono (fun _ x => x.le))).trans_lt
    (half_lt_self e)

theorem AllMixed.bound (p q : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    ‖W p q t‖ ≤ modulus θ (pad t) := by
  have a := (h p).prices.samples t
  exact le_of_tendsto (r p q _ u _ a).norm (h.bound p q a u)

omit [NeBot f] in
theorem AllMixed.diagonal (p : ℕ) :
    Represents (span N₁) (curve N₁ b k (fun i => C i p)) f (fun u => (W p p u).re) := by
  intro t u x a
  refine (Complex.continuous_re.continuousAt.tendsto.comp (r p p t u x a)).congr' ?_
  filter_upwards [(h p).legal] with i g
  exact across_re g.1 g.2.1 _ _

theorem AllMixed.real (p : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    ((W p p t).re:ℂ) = W p p t := by
  have a := (h p).prices.samples t
  refine tendsto_nhds_unique ((h p).actual (r.diagonal h p) u a) ((r p p _ u _ a).congr ?_)
  intro i
  exact across_diag _ _

#print axioms AllMixed
#print axioms AllMixed.continuous
#print axioms AllMixed.bound
#print axioms AllMixed.diagonal
#print axioms AllMixed.real
end YMCS.Torus.WilsonLoop.Profile
