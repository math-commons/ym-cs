import PeakBallRow
/-!
# Local Caccioppoli inequality for a translation-invariant elliptic operator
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

def Elliptic (T : α → (Axis → Uniform M) → Uniform M) (h E : ℝ) :=
  ∀ (V : Axis → Uniform M) (b : ℝ), 0 ≤ b → (∀ a, whole h (T a V) ≤ b) →
    ∀ i j, whole h (jump (Prediction.d M j) (V i)) ≤ E*b

def Residual (T : α → (Axis → Uniform M) → Uniform M) (F : Axis → Uniform M)
    (o : Site M) (h R G : ℝ) :=
  ∀ a x, radius h o x ≤ R → ‖T a F x‖ ≤ G*h

def caccioppoliCost (h r b E K G : ℝ) :=
  E*(K*crossingCost h r b + 8000*r*√r*(G*h))

omit [Fintype α] in
theorem Elliptic.cutoff (f : Elliptic T₀ h E) (rows : ∀ i, Row (T₀ i) h K)
    (hh : 0 < h) (hr : h ≤ r) (a : r ≤ R) (d : R ≤ 61*r) (hk : 0 ≤ K)
    (hg : 0 ≤ G) (size : ∀ i x, ‖F i x‖ ≤ 2)
    (e : Residual T₀ F o h (2*R) G)
    (local₀ : ∀ i, localNorm h o (2*R+2*r) (F i) ≤ b)
    (margin : s+h ≤ R) (i j : Axis) :
    localNorm h o s (jump (Prediction.d M j) (F i)) ≤ caccioppoliCost h r b E K G := by
  have rp := hh.trans_le hr
  have cp := crossing_pos hh rp ((local_nonneg hh _ _ _).trans (local₀ 0))
  unfold caccioppoliCost
  refine (mask_gradient hh margin (rp.trans_le a) o j (F i)).trans
    (f (maskedField h o R F) _ (by positivity) ?_ i j)
  intro z
  have x := (rows z).cross hh hr a d size local₀
  have y := masked hh hr a d (mul_nonneg hg hh.le) (e z)
  have v := (whole_add _ _ _).trans (add_le_add x y)
  rwa [sub_add_cancel] at v

#print axioms Elliptic.cutoff

end YMCS.Peak.Lattice
