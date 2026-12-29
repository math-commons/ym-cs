import PeakFlatCompare
/-!
# Select the last dyadic length below a fixed physical width
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

lemma last_length (hh : 0 < h) (a : h ≤ t) :
    ∃ k : ℕ, (2:ℝ)^k*h ≤ t ∧ t ≤ 2*((2:ℝ)^k*h) := by
  obtain ⟨k,p⟩ := pow_unbounded_of_one_lt (t/h) (by norm_num : (1:ℝ) < 2)
  have ex : ∃ k : ℕ, t < (2:ℝ)^k*h := ⟨k,(div_lt_iff₀ hh).mp p⟩
  have s₀ := Nat.find_spec ex
  have low (j : ℕ) (e : j < Nat.find ex) : (2:ℝ)^j*h ≤ t :=
    le_of_not_gt (Nat.find_min ex e)
  cases z : Nat.find ex with
  | zero => rw [z,pow_zero,one_mul] at s₀; exact (a.not_gt s₀).elim
  | succ j =>
    rw [z,pow_succ',mul_assoc] at s₀
    exact ⟨j,low j (by omega),s₀.le⟩

theorem First.oscillation (f : First w o h s K) (hk : 0 ≤ K) (hh : 0 < h)
    (wide : Wide M h s) (ht : t ≤ s) (hr : h ≤ r) (b₀ : 2*r ≤ t)
    (hit : radius h o x ≤ r) (e₀ : Second w o h s K) (e : Second w x h s K)
    (hb : 0 ≤ b) (price₀ : 2*(K*r) ≤ t*b) :
    ‖w x - w o‖ ≤ 16*K*fourth t + b := by
  obtain ⟨k,a,d⟩ := last_length hh (show h ≤ t by linarith)
  have p : (↑(2^k:ℕ):ℝ) * h ≤ s := by simpa using a.trans ht
  have z := f.compare hk hh wide (n:=2^k) (by positivity) p hr
    (by push_cast; linarith) hit hb (by push_cast; linarith only [price₀,mul_le_mul_of_nonneg_right d hb])
  have m₀ := e₀.dyadic hk hh wide k (a.trans ht)
  have m₁ := e.dyadic hk hh wide k (a.trans ht)
  rw [norm_sub_rev] at m₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tentMean (2^k) w x) _).trans ?_
  have m₂ := norm_sub_le_norm_sub_add_norm_sub (tentMean (2^k) w x) (tentMean (2^k) w o) (w o)
  linarith only [m₀,m₁,m₂,z,mul_le_mul_of_nonneg_left (fourth_mono a) hk]

#print axioms last_length
#print axioms First.oscillation

end YMCS.Peak.Lattice
