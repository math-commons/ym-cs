import StripCutMixRatio
/-! Sporadic inequalities for triples of consecutive times suffice to certify the whole spectral interval. -/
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

def Sporadic (E : ℝ → Table) (m : ℝ) :=
  ∀ i N : ℕ, ∃ n ≥ N, step E i (n+1) ≤ exp (-m)*step E i n

lemma Spectral.ratios {m : ℝ} (p : Spectral E μ) (h : Sporadic E m) (i n : ℕ) :
    step E i (n+1) ≤ exp (-m)*step E i n := by
  by_contra! b
  have a (r : ℕ) (l : n ≤ r) : 0 < step E i (r+1) - exp (-m)*step E i r := by
    induction r, l using Nat.le_induction with
    | base => exact sub_pos.mpr b
    | succ r _ ih => exact (mul_pos (exp_pos _) ih).trans_le (p.propagate i r _)
  obtain ⟨j,y,u⟩ := h i n
  exact (sub_pos.mp (a j y)).not_ge u

theorem Spectral.sparse_iff {m : ℝ} (p : Spectral E μ) (b : 0 < m) :
    Spectral E (2*m) ↔ Sporadic E m := by
  constructor
  · intro v i N
    exact ⟨N,le_rfl,by simpa only [show 2*m/2 = m by ring] using v.ratio i N⟩
  intro h
  apply (p.step_iff b).mpr
  intro i
  refine ⟨step E i 0,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    refine (p.ratios h i n).trans ?_
    rw [Nat.cast_succ,show -((n:ℝ)+1)*m = -m + -(n:ℝ)*m by ring,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
