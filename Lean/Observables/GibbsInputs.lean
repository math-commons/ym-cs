import GibbsActual
import SliceBand

/-!
# Three ways to bound the one-step transfer on the readout kernel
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

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}

variable [FiniteDimensional ℂ E] {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable {Q₀ S₀ : Slab.V H →L[ℂ] Slab.V H} {b₀ f₀ h₀ η : ℝ}
  {κ : Type} [Fintype κ] {ρ : κ → ℝ} {G₀ : κ → Slab.V H → Slab.V H}
  {C₀ : κ → Slab.V H → Z}

theorem by_form (p : warm H) (d : B ≤ m) (k : Module.finrank ℂ E ≤ r)
    (b : Restricted (tick H 1) π₀ q) (u : q ≤ target m B * mean H m) : Margin H r m B :=
  ⟨p,d,E,inferInstance,inferInstance,inferInstance,π₀,k,fun v e =>
    (b v e).trans (mul_le_mul_of_nonneg_right u (sq_nonneg _))⟩

theorem blocks (p : warm H) (i : 0 < m) (d : B ≤ m) (k : Module.finrank ℂ E ≤ r)
    (s : Cuts Q₀ S₀ π₀) (e : Estimates (tick H 1) Q₀ S₀ (mean H m) f₀ h₀ b₀)
    (j : f₀ ≤ target m B) (l : h₀ ≤ target m B)
    (c : b₀^2 ≤ (target m B-f₀)*(target m B-h₀)) : Margin H r m B := by
  have z := (mean_pos p i).le
  refine by_form p d k (slab_bound s (tick_sym H 1) z e) ?_
  rw [mul_comm (target m B)]
  exact mul_le_mul_of_nonneg_left ((target_iff ..).mpr ⟨j,l,c⟩) z

omit [InnerProductSpace ℂ Z] in
theorem comparison (p : warm H) (d : B ≤ m) (k : Module.finrank ℂ E ≤ r)
    (e : LocalCost ρ G₀ (tick H 1) C₀ a b)
    (g : Comparison ρ G₀ π₀ δ η) (u : a+b*(1-δ*(1-2*η)) ≤ target m B * mean H m) :
    Margin H r m B := by_form p d k (e.restrict g) u

theorem conditional (p : warm H) (d : B ≤ m) (k : Module.finrank ℂ E ≤ r)
    {A₀ : Slab.V H →L[ℂ] Z} {P₀ : Z →L[ℂ] Z} {cost : Slab.V H → ℝ}
    (f : ConditionalForm (tick H 1) π₀ A₀ P₀ cost h₀ C D a)
    (e : h₀+C*D ≤ (1-C*a)*(target m B * mean H m)) : Margin H r m B := by
  apply by_form p d k f.bound
  rw [div_le_iff₀ (sub_pos.mpr f.absorb),mul_comm _ (1-C*a)]
  exact e

#print axioms by_form
#print axioms blocks
#print axioms comparison
#print axioms conditional

end YMCS.Five.Exterior.OneSquare.Gibbs
