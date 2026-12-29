import PeakBallTravel
/-!
# Only two nested first-derivative estimates are needed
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

structure Interior (F : Axis → Uniform M) (o : Site M) (h K : ℝ) : Prop where
  raw : ∀ r : ℝ, h ≤ r → r ≤ 1 → ∀ i, Gradient (F i) o h (60*r) (K*√r)
  shifted : ∀ r : ℝ, 0 < r → h ≤ r^2 → r ≤ 1 →
    ∀ y, Hops h (6*r^2) y → ∀ b, (∀ j, localNorm h o (48*r) (jump y (F j)) ≤ b) →
      ∀ i, Gradient (jump y (F i)) o h (20*r)
      (K*(r*√r + b/r))

def gain (K : ℝ) := 12*K*(1+12*K)

lemma gain_pos (hk : 0 ≤ K) : 0 ≤ gain K := by unfold gain; positivity

lemma Interior.jump (f : Interior F o h K) (hh : 0 < h) (hk : 0 ≤ K)
    (hr : h ≤ r) (hi : r ≤ 1) (hy : Hops h (6*z) y) (a : z ≤ r) :
    localNorm h o (48*r) (Lattice.jump y (F i)) ≤ 12*K*z*√r :=
  (hy.jump_le hh (by positivity) (f.raw r hr hi i) (by linarith only [a])).trans_eq (by ring)

theorem Interior.first (f : Interior F o h K) (hh : 0 < h) (hk : 0 ≤ K)
    (hs : s ≤ 1) : First (F i) o h s (gain K) := by
  intro a r hr ra high y hy
  have rp := hh.trans_le hr
  have ap := rp.trans_le ra
  have u := (local_order hh o (show 6*a ≤ 48*a by linarith) (Lattice.jump y (F i))).trans
    (f.jump (i:=i) hh hk (hr.trans ra) (high.trans hs) hy ra)
  have v : 12*K*r*√a ≤ gain K*r*√a := by
    have e : 12*K ≤ gain K := le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))
    gcongr
  rw [← physical_sq hh]
  exact (pow_le_pow_left₀ (local_nonneg hh _ _ _) (u.trans v) 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt ap.le,mul_comm])

#print axioms Interior.jump
#print axioms Interior.first

end YMCS.Peak.Lattice
