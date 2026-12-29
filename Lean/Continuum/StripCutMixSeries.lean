import StripCutMixRank
import StripCutMixPhases
/-! Polarization recovers the convergent complex matrix entries from the diagonal series. -/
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

theorem series_entries {A : ℕ × ℕ → Table}
    (h : ∀ D z, HasSum (fun a => form D z (A a)) (form D z V)) (i j : ℕ) :
    HasSum (fun a => A a i j) (V i j) := by
  let w := fun n => h (tests (Nat.pair i (Nat.pair j n))) (vector (Nat.pair i (Nat.pair j n)))
  have v := (((w 0).sub (w 1)).sub
    (((w 2).sub (w 3)).mul_left Complex.I)).div_const 4
  change HasSum (fun a => decode (fun n => form (tests n) (vector n) (A a)) i j)
    (decode (fun n => form (tests n) (vector n) V) i j) at v
  simpa only [decode_form] using v

theorem entry_series (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (p : 0 < b) (l : b < t)
    (c : ∀ D z, form D z V = (value X Q k μ t b D z : ℂ)) (i j : ℕ) :
    HasSum (fun r => mode X Q k μ t b r i j) (V i j) := by
  refine series_entries (A := mode X Q k μ t b) ?_ i j
  intro D z
  simp_rw [mode_form,c]
  exact Complex.hasSum_ofReal.mpr
    (pair_sum (mix_bound D (orient k ∘ z) a) u (p.trans l) m p.le l).hasSum

theorem positive_sum {A : ℕ × ℕ → Table}
    (h : ∀ i j, HasSum (fun a => A a i j) (V i j)) (p : ∀ a, positive (A a)) :
    positive V := by
  intro D z
  have w : HasSum (fun a => form D z (A a)) (form D z V) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (h i j).mul_left _
  exact ge_of_tendsto w (.of_forall fun d => sum_nonneg fun a _ => p a D z)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
