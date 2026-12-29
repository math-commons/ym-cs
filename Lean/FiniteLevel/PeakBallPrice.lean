import PeakBallCutoff
/-!
# A mesh-free constant for both applications of the cutoff estimate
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
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}

def interiorCost (E K G : ℝ) := E*(48000*K+16000*G)

lemma interiorCost_pos (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    0 ≤ interiorCost E K G := by unfold interiorCost; positivity

lemma caccioppoli_le (hh : 0 < h) (hr : 0 < r) (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (small : h/r*√r ≤ z) (vol : r*√r ≤ z) (mass₀ : b/r ≤ 8000*z) :
    caccioppoliCost h r b E K (2*G) ≤ h*(interiorCost E K G*z) := by
  have e : crossingCost h r b = h*(2*(b/r)+32000*(h/r*√r)) := by
    unfold crossingCost
    field_simp
  rw [caccioppoliCost,e,interiorCost]
  have a : 2*(b/r)+32000*(h/r*√r) ≤ 48000*z := by linarith only [mass₀,small]
  have v : 8000*r*√r*(2*G*h) ≤ 8000*z*(2*G*h) := by
    rw [mul_assoc 8000 r]
    gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a hh.le) hk) v) he).trans_eq ?_
  ring

theorem raw_price (hh : 0 < h) (hr : h ≤ r) (hi : r ≤ 1)
    (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    caccioppoliCost h r (8000*r*√r) E K (2*G) ≤ h*(interiorCost E K G*√r) := by
  have rp := hh.trans_le hr
  apply caccioppoli_le hh rp he hk hg
  · exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((div_le_one rp).mpr hr)
  · exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hi
  exact le_of_eq (by field_simp)

theorem shifted_price (hr : 0 < r) (hh : 0 < h) (a : h ≤ r^2) (hb : 0 ≤ b)
    (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    caccioppoliCost h r b E K (2*G) ≤ h*(interiorCost E K G*(r*√r + b/r)) := by
  have p : 0 ≤ b/r := by positivity
  have d := le_add_of_nonneg_right (a:=r*√r) p
  apply caccioppoli_le hh hr he hk hg
  · exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr (a.trans_eq (sq r)))
      (Real.sqrt_nonneg _)).trans d
  · exact d
  linarith only [p,show 0 ≤ r*√r by positivity]

#print axioms raw_price
#print axioms shifted_price

end YMCS.Peak.Lattice
