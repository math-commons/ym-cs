import StripCutMixSparse
import StripCutMixSignal
/-! A cutoff criterion involving only three neighbouring positive times per probe and no unknown prefactors. -/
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

def Three (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i N : ℕ, ∃ n ≥ N, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a in atTop, ∀ᶠ r in atTop,
      unitDifference g k U i (n+1) (φ a) (σ (φ a) r) -
        exp (-m)*unitDifference g k U i n (φ a) (σ (φ a) r) < ε

theorem Iteration.three_iff {m : ℝ} (w : Iteration g k U μ σ φ Z E)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Spectral E (2*m) ↔ Three g k U σ φ m := by
  rw [w.spectral.sparse_iff p]
  have v (n : ℕ) := (l.comp w.volume.tendsto_atTop).eventually
    (eventually_gt_atTop (((n+1:ℕ):ℝ)+1))
  have u (i n : ℕ) := (w.unit_outer i (n+1)).sub ((w.unit_outer i n).const_mul (exp (-m)))
  constructor
  · intro q i N
    obtain ⟨n,h,b⟩ := q i N
    refine ⟨n,h,fun ε e => ?_⟩
    filter_upwards [v (n+1),v n,(u i n).eventually (gt_mem_nhds
      ((sub_nonpos.mpr b).trans_lt e))] with a y z d
    exact ((w.unit_inner i (n+1) (φ a) y).sub
      ((w.unit_inner i n (φ a) z).const_mul (exp (-m)))).eventually (gt_mem_nhds d)
  intro q i N
  obtain ⟨n,h,b⟩ := q i N
  refine ⟨n,h,?_⟩
  by_contra! a
  obtain ⟨ε,r,s⟩ := exists_between (sub_pos.mpr a)
  refine s.not_ge (le_of_tendsto (u i n) ?_)
  filter_upwards [v (n+1),v n,b ε r] with t y z d
  exact le_of_tendsto ((w.unit_inner i (n+1) (φ t) y).sub
    ((w.unit_inner i n (φ t) z).const_mul (exp (-m)))) (d.mono fun _ j => j.le)

theorem Iteration.both {m : ℝ} (w : Iteration g k U μ σ φ Z E)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Dynamic E ∧ Spectral E (2*m) ↔
    (∃ j, ∃ δ > 0, persistsAt g k U σ φ j 1 δ) ∧ Three g k U σ φ m :=
  and_congr (w.dynamic_iff l one_pos) (w.three_iff l p)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
