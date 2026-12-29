import GibbsRate

/-!
# The scaled deficit on the kernel of a finite-dimensional readout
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

def deficit (H : Strip.Cutoff.Panel) (m : ℕ) (v : Slab.V H) :=
  (m:ℝ) * (mean H m * ‖v‖^2 - (⟪v,tick H 1 v⟫_ℂ).re)

def Controls (H : Strip.Cutoff.Panel) (m : ℕ) (π₁ : Slab.V H →ₗ[ℂ] E) (B : ℝ) :=
  ∀ v, π₁ v = 0 → B*mean H m * ‖v‖^2 ≤ deficit H m v

def Margin (H : Strip.Cutoff.Panel) (r m : ℕ) (B : ℝ) :=
  warm H ∧ B ≤ m ∧ Form H r (target m B * mean H m)

lemma controls_iff (i : 0 < m) :
    Controls H m π₀ B ↔ Restricted (tick H 1) π₀ (target m B * mean H m) := by
  have d : 0 < (m:ℝ) := by exact_mod_cast i
  have w (x : ℝ) : (m:ℝ) * (target m B * mean H m * x) =
      (m:ℝ) * mean H m * x - B*mean H m*x := by unfold target;field_simp
  constructor
  · intro h v e
    apply le_of_mul_le_mul_left _ d
    rw [w]
    have s := h v e
    rw [deficit] at s
    linarith only [s]
  intro h v e
  have s := mul_le_mul_of_nonneg_left (h v e) d.le
  rw [w] at s
  rw [deficit]
  linarith only [s]

theorem Margin.check (h : Margin H r m B) (i : 0 < m) : Check H r m (exp (-B)) :=
  ⟨h.1,_,target_nn i h.2.1,target_pow i h.2.1,h.2.2⟩

theorem Check.margin (h : Check H r m (exp (-(2*B)))) (i : 0 < m)
    (a : 0 ≤ B) (p : 2*B ≤ m) : Margin H r m B := by
  obtain ⟨w,q,b,c,f⟩ := h
  obtain ⟨E,_,_,_,A,k,s⟩ := f
  refine ⟨w,by linarith,E,inferInstance,inferInstance,inferInstance,A,k,fun v e => ?_⟩
  exact (s _ e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (target_lower i a p c) (mean_pos w i).le) (sq_nonneg _))

theorem margin [FiniteDimensional ℂ E] (p : warm H) (i : 0 < m) (b : B ≤ m)
    (k : Module.finrank ℂ E ≤ r) (a : Controls H m π₀ B) : Margin H r m B :=
  ⟨p,b,E,inferInstance,inferInstance,inferInstance,π₀,k,(controls_iff i).mp a⟩

#print axioms controls_iff
#print axioms Margin.check
#print axioms Check.margin
#print axioms margin

end YMCS.Five.Exterior.OneSquare.Gibbs
