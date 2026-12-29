import GibbsMonotone

/-!
# Coordinate readout on the first r transfer modes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

def Form (H : Strip.Cutoff.Panel) (r : ℕ) (q : ℝ) :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : FiniteDimensional ℂ E)
    (π₁ : Slab.V H →ₗ[ℂ] E), Module.finrank ℂ E ≤ r ∧ Restricted (tick H 1) π₁ q

def head (H : Strip.Cutoff.Panel) (r : ℕ) :
    Slab.V H →ₗ[ℂ] (↥(Band.first H r) → ℂ) :=
  LinearMap.pi (fun i => innerₛₗ ℂ (frame H i.val))

lemma head_rank (H : Strip.Cutoff.Panel) (r : ℕ) :
    Module.finrank ℂ (↥(Band.first H r) → ℂ) ≤ r := by
  have a : (Band.first H r).card ≤ (range r).card :=
    card_le_card_of_injOn (fun i => ((listing H).symm i).val)
      (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ e => (listing H).symm.injective (Fin.ext e))
  simpa using a

lemma head_bound (H : Strip.Cutoff.Panel) (r : ℕ) :
    Restricted (tick H 1) (head H r) (Strip.Cutoff.raw H r) := by
  intro v y
  have a : ‖v‖^2 = Complex.re ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [a,← (frame H).sum_inner_mul_inner v v,
    ← (frame H).sum_inner_mul_inner v (tick H 1 v),Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [tick_coeff,pow_one]
  by_cases b : i ∈ Band.first H r
  · have e : ⟪frame H i,v⟫_ℂ = 0 := congrFun y ⟨i,b⟩
    simp [e]
  exact mul_le_mul_of_nonneg_right (Band.beyond b) (coeff_nn H v i)

lemma upper (k : Strip.Cutoff.raw H r ≤ q) : Form H r q := by
  refine ⟨(↥(Band.first H r) → ℂ),inferInstance,inferInstance,inferInstance,head H r,head_rank H r,?_⟩
  intro v e
  exact (head_bound H r v e).trans (mul_le_mul_of_nonneg_right k (sq_nonneg _))

#print axioms head_rank
#print axioms head_bound
#print axioms upper

end YMCS.Five.Exterior.OneSquare.Gibbs
