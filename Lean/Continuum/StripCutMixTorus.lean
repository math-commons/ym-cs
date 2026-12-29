import StripCutMixReflect
import StripCutMixPlane
/-! Reflection positivity for the actual fixed-volume limits. The labels may repeat, and the times need not agree. -/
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

def TorusPositive (E : ℝ → Table) (t : ℝ) :=
  ∀ (ι : ℕ → ℕ) (τ : ℕ → ℝ), (∀ i, 0 < τ i ∧ 2*τ i < t) →
    positive (reflectedTable E ι τ)

theorem torus (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (l : 0 < t)
    (c : ∀ b : ℝ, 0 < b → b < t → ∀ D z, form D z (E b) = (value X Q k μ t b D z : ℂ)) :
    TorusPositive E t :=
  fun ι τ h D z => reflection_form (τ := τ) u a m l c ι D z (fun i _ => h i)

theorem Limits.reflected {U : ℕ → Tests α R x y} (w : Limits g k U φ X Q)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (s : StrictMono φ) (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (l : 0 < t) :
    TorusPositive (fun b => recover (value X Q k μ t b)) t := by
  refine torus (k := k) u a m l ?_
  intro b q h
  exact (w t b μ q h _ _ (arc p e r s (sub_pos.mpr h)) (arc p e r s q)).2.2

def Reflection (E : ℝ → Table) :=
  ∀ (ι : ℕ → ℕ) (τ : ℕ → ℝ), (∀ i, 0 < τ i) → positive (reflectedTable E ι τ)

theorem Outer.reflection (o : Outer Z φ E) (w : Expansion S L k μ P Z)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (m : 0 < μ) :
    Reflection E := by
  intro ι τ q D z
  apply ge_of_tendsto (form_limit (B := fun n => reflectedTable (Z (φ n)) ι τ) D z
    (fun i j => o _ (add_pos (q i) (q j)) (ι i) (ι j)))
  have a := l.comp s.tendsto_atTop
  have h : ∀ᶠ n in atTop, ∀ i ∈ D, 2*τ i < L (φ n) :=
    (eventually_all_finset _).mpr fun i _ => a.eventually (eventually_gt_atTop _)
  filter_upwards [h,a.eventually (eventually_gt_atTop 0)] with n v b
  exact reflection_form (S.heat _ _ b b) (w.bound (φ n)) m b (w.formula (φ n))
    ι D z (fun i h => ⟨q i,v i h⟩)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
