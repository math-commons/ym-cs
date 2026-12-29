import StripCutWordTranslation
/-! Concrete mesh offsets for every countable bounded list of nonnegative physical delays, including zeros. -/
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
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}

variable {e : ℕ → ℕ} {h' : ℝ} {V₁ V₂ : ℝ → Mixed.Table}
    {Z₁ Z₂ : ℕ → ℝ → Mixed.Table} {ψ₀ : ℕ → ℕ}
variable {J : ℕ → ℕ → ℕ} {δ₁ δ₂ : ℕ → ℝ}

def slots (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) :=
  if 0 < t then ticksAt α R t i else 0

lemma slots_fit (p : ∀ i, 0 < α i) (r : 0 < R) (u : x ≤ y) (i : ℕ) :
    slots α R x i ≤ slots α R y i := by
  by_cases a : 0 < x
  · simp only [slots,if_pos a,if_pos (a.trans_le u)]
    exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right u r.le) (p i).le))
  simp [slots,a]

lemma slots_limit (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (u : 0 ≤ x) :
    Tendsto (fun i => α i/R * slots α R x i) atTop (𝓝 x) := by
  rcases u.eq_or_lt with e|a
  · subst x; simp [slots]
  simp only [slots,if_pos a]
  exact reading_limit p z r a

lemma slots_offsets (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (v : ∀ i, 0 ≤ τ i) (u : ∀ i, τ i ≤ x) :
    Offsets α R (slots α R x) (fun j => slots α R (τ j)) τ :=
  ⟨fun j => slots_fit p r (u j),fun j => slots_limit p z r (v j),v⟩

lemma slots_width (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (w : Width α R d h) (u : 0 ≤ x) :
    Width α R (fun i => d i+slots α R x i) (h+x) := by
  refine (Tendsto.add w (slots_limit p z r u)).congr' (.of_forall fun i => ?_)
  simp only [duration,Nat.cast_add,Nat.cast_one]
  ring

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
