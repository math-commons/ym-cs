import StripCutMixStep
/-! A necessary and sufficient diagonal test on the signed regulator with both times on the same volume and mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def unitDifference (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (i n a r : ℕ) :=
  (sampledPair g k (U i a) (L a) ((n:ℝ)+1) r).re -
  (sampledPair g k (U i a) (L a) (((n+1:ℕ):ℝ)+1) r).re

def UnitTest (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i, ∃ C : ℝ, ∀ n : ℕ, ∀ δ : ℝ, exp (-(n:ℝ)*m)*C < δ →
    ∀ᶠ a in atTop, ∀ᶠ r in atTop, unitDifference g k U i n (φ a) (σ (φ a) r) < δ

lemma Iteration.unit_inner (w : Iteration g k U μ σ φ Z E) (i n a : ℕ)
    (p : ((n+1:ℕ):ℝ)+1 < L a) :
    Tendsto (fun r => unitDifference g k U i n a (σ a r)) atTop (𝓝 (step (Z a) i n)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp
    (w.inner a ((n:ℝ)+1) (by positivity) (by push_cast at p; linarith) i i)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (w.inner a _ (by positivity) p i i))

lemma Iteration.unit_outer (w : Iteration g k U μ σ φ Z E) (i n : ℕ) :
    Tendsto (fun a => step (Z (φ a)) i n) atTop (𝓝 (step E i n)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp
    (w.outer ((n:ℝ)+1) (by positivity) i i)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp
      (w.outer (((n+1:ℕ):ℝ)+1) (by positivity) i i))

theorem Iteration.unit_iff {m : ℝ} (w : Iteration g k U μ σ φ Z E) (l : Tendsto L atTop atTop)
    (p : 0 < m) : Spectral E (2*m) ↔ UnitTest g k U σ φ m := by
  rw [w.spectral.step_iff p]
  have v (n : ℕ) := (l.comp w.volume.tendsto_atTop).eventually
    (eventually_gt_atTop (((n+1:ℕ):ℝ)+1))
  constructor
  · intro q i
    obtain ⟨C,h⟩ := q i
    refine ⟨C,fun n δ a => ?_⟩
    filter_upwards [v n,(w.unit_outer i n).eventually (gt_mem_nhds ((h n).trans_lt a))]
      with t b u
    exact (w.unit_inner i n (φ t) b).eventually (gt_mem_nhds u)
  intro q i
  obtain ⟨C,h⟩ := q i
  refine ⟨C,fun n => ?_⟩
  by_contra! a
  obtain ⟨δ,b,c⟩ := exists_between a
  refine c.not_ge (le_of_tendsto (w.unit_outer i n) ?_)
  filter_upwards [v n,h n δ b] with t u d
  exact le_of_tendsto (w.unit_inner i n (φ t) u) (d.mono fun _ r => r.le)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
