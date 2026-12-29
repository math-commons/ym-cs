import BroadExterior

/-!
# A fixed positive energy scale for all spatial aspect ratios
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

def Separation (X : ℕ → ℝ) (d : ℕ) (μ : ℝ) :=
  ∀ j, d ≤ j → 0 < X j → μ ≤ energy X j - energy X 0

def Population (X : ℕ → ℝ) (d : ℕ) (t μ : ℝ) :=
  (∑' i, thermal X t (i+d)) ≤ (d.factorial:ℝ)*exp (-μ*t)

def Estimates (F : Box) (d : ℕ) (R s μ : ℝ) :=
  ∀ x y, R ≤ x → R ≤ y → ∀ X, HeatList (fun t => F t x y) X →
    Separation X d μ ∧
    ∀ t, R ≤ t → x ≤ width d s t → y ≤ width d s t →
      Population X d t μ ∧ mass (thermal X t) ≤ d+1

lemma population (j : 0 < d) (v : lowBand X d t μ) : Population X d t μ := by
  have a : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have b : exp (-(d:ℝ)*μ*t) = exp (-μ*t)^d := by rw [← exp_nat_mul]; congr 1; ring
  by_contra! h
  unfold Population at h
  have w := pow_lt_pow_left₀ (lt_of_not_ge h) (by positivity) j.ne'
  rw [mul_pow,← b] at w
  exact w.not_ge (v.2.trans (mul_le_mul (by simpa using pow_le_pow_right₀ a j)
    (div_le_self (exp_pos _).le (one_le_pow₀ (cost_one _) (n:=4)))
    (allowance_pos ..).le (by positivity)))

theorem estimates (z : Trace F) (l : Family F d M R) (j : 0 < d) (k : 0 < R)
    (v : 0 ≤ s) (a : 0 < μ) (e : charge d*s ≤ d*(M-μ)) :
    Estimates F d R s μ := by
  obtain ⟨σ⟩ := spectra z
  intro x y b c X w
  have r := w.unique (σ.heat x y (k.trans_le b) (k.trans_le c))
    (Eventually.frequently (Eventually.of_forall fun _ => rfl))
  have g (t : ℝ) (u : R ≤ t) (p : x ≤ width d s t) (q : y ≤ width d s t) :
      Exterior.u (thermal X t) (d+1) ≤ allowance d μ t := by
    rw [r]
    exact exterior l j k v a e u ⟨b,p⟩ ⟨c,q⟩ σ
  constructor
  · have h := b.trans (le_max_left x y)
    have f := width_ge d v (k.trans_le h)
    exact (low_of_value w (k.trans_le h) j
      (g _ h ((le_max_left ..).trans f) ((le_max_right ..).trans f))).1
  intro t u p q
  have d₀ := k.trans_le u
  have o := g t u p q
  refine ⟨population j (low_of_value w d₀ j o),?_⟩
  simpa using mass_le (thermal_list w d₀) (Nat.succ_pos d)
    (o.trans (under j d₀ a).le)

#print axioms population
#print axioms estimates

end YMCS.Five.Exterior.Broad
