import StripCutMixDiag
import StripCutMixRaw
/-! The full common spectral interval is detected by consecutive integer times of each diagonal alone. -/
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

variable {m : ℝ}

lemma tail_steps {u : ℕ → ℝ} {x : ℝ} (h : 0 < m) (l : Tendsto u atTop (𝓝 x))
    (p : ∀ n : ℕ, u n - u (n+1) ≤ exp (-(n:ℝ)*m)*C) (n : ℕ) :
    u n - x ≤ exp (-(n:ℝ)*m)*(C/(1-exp (-m))) := by
  let v := fun n : ℕ => exp (-(n:ℝ)*m)*(C/(1-exp (-m)))
  have a : 0 < 1-exp (-m) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have b (i : ℕ) : v i - v (i+1) = exp (-(i:ℝ)*m)*C := by
    unfold v
    rw [Nat.cast_add,Nat.cast_one,show -((i:ℝ)+1)*m = -(i:ℝ)*m + -m by ring,exp_add]
    field_simp
  have y : Monotone (fun i => u i - v i) := by
    refine monotone_nat_of_le_succ fun i => ?_
    have q := p i
    rw [← b i] at q
    linarith
  have j : Tendsto v atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def,v] using
      ((exp_vanish h).comp tendsto_natCast_atTop_atTop).mul_const (C/(1-exp (-m)))
  have w : u n - v n ≤ x - 0 :=
    ge_of_tendsto (l.sub j) ((eventually_ge_atTop n).mono fun _ e => y e)
  change u n - x ≤ v n
  linarith

def step (E : ℝ → Table) (i n : ℕ) :=
  (E ((n:ℝ)+1) i i).re - (E (((n+1:ℕ):ℝ)+1) i i).re

def StepBound (E : ℝ → Table) (m : ℝ) :=
  ∀ i, ∃ C : ℝ, ∀ n : ℕ, step E i n ≤ exp (-(n:ℝ)*m)*C

theorem Spectral.step_iff (p : Spectral E μ) (h : 0 < m) :
    Spectral E (2*m) ↔ StepBound E m := by
  constructor
  · intro q i
    refine ⟨(E 1 i i).re,fun n => ?_⟩
    have v := (margin_iff p m).mp (p.gap_iff.mp q) n (n+1) {i} (fun _ => 1)
    simpa [margin,form,step] using v
  intro q
  obtain ⟨V,v,_⟩ := p.vacuum
  refine diagonal_gap p v fun i => ?_
  obtain ⟨C,w⟩ := q i
  have l := Complex.continuous_re.continuousAt.tendsto.comp ((v i i).comp sample_times)
  exact ⟨C/(1-exp (-m)),fun n => tail_steps h l w n⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
