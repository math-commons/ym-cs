import GibbsInputs

/-!
# Two-boundary cancellation at the one-step Gibbs normalization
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

def SliceTest (H : Strip.Cutoff.Panel) (m : ℕ) (π₁ : Slab.V H →ₗ[ℂ] E)
    (J : Slab.V H → Z) (δ : ℝ) :=
  ∀ v, π₁ (tick H 1 v) = 0 →
    ‖J (tick H 1 v)‖ = ‖tick H 1 v‖ ∧
    ∃ G Y, Slice (J (tick H 1 v)) G Y ((mean H m)^2 * ‖v‖^2) δ

theorem slice (p : warm H) (i : 0 < m) (d : B ≤ m) (k : Module.finrank ℂ E ≤ r)
    {J : Slab.V H → Z} (s : SliceTest H m π₀ J δ) (o : 0 < δ) (l : δ ≤ 1)
    (b : 1-δ ≤ (1+δ)*target m B ^ 2) : Margin H r m B := by
  have e := mul_nonneg (target_nn i d) (mean_pos p i).le
  apply by_form p d k (π₀:=π₀.comp (tick H 1).toLinearMap) _ le_rfl
  apply restrict_of_sq e
  intro v z
  obtain ⟨a,G,Y,h⟩ := s v z
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+δ)
  rw [← a]
  exact (h.contract o l).trans ((mul_le_mul_of_nonneg_right b
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring))

lemma price (i : 0 < m) (d : B ≤ m) (b : 2*B ≤ δ*m) (p : 0 ≤ δ) :
    1-δ ≤ (1+δ)*target m B ^ 2 := by
  have h : 2*(B/m) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < m)]
    exact b
  have k := target_nn i d
  unfold target at *
  nlinarith only [h,sq_nonneg (B/m),mul_nonneg p (sq_nonneg (1-B/m))]

#print axioms slice
#print axioms price

end YMCS.Five.Exterior.OneSquare.Gibbs
