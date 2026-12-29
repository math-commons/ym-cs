import PeakHodgeBound
/-!
# Pairing a corrected field with the vacuum convolution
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
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}

def Coefficients (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h K : ℝ) :=
  ∀ j, Row (fun V => P V j) h K

def PositiveExact (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h c : ℝ) :=
  ∀ V, exactField V → c*(∑ j, whole h (V j)^2) ≤ ∑ j, pair h (V j) (P V j)

theorem Coefficients.apply_corrected (f : Coefficients P h K)
    (F : Axis → Uniform M) (i j : Axis) :
    P (corrected i F) j = delta i (P F j) - P (sliceField i (channel F)) j := by
  have a : P (jumped (Prediction.d M i) F) j = delta i (P F j) :=
    (f j).commutes (Prediction.d M i) F
  rw [corrected,map_sub,Pi.sub_apply,a]

theorem Coefficients.pair_corrected (f : Coefficients P h K)
    (F : Axis → Uniform M) (i : Axis) :
    ∑ j, pair h (corrected i F j) (P (corrected i F) j) =
      ∑ j, (pair h (deltaStar i (F j)) (flatCurl (P F) i j) -
        pair h (corrected i F j) (P (sliceField i (channel F)) j)) := by
  simp only [f.apply_corrected,pair_sub_right,sum_sub_distrib,exact_identity]

lemma correct_cost (h : ℝ) (F : Axis → Uniform M) (i j : Axis) :
    whole h (deltaStar i (F j)) ≤ whole h (corrected i F j) + whole h (channel F) := by
  rw [deltaStar_norm]
  have a := (whole_add h (corrected i F j) (sliceField i (channel F) j)).trans
    (add_le_add le_rfl (slice_cost _ _ _ _))
  have eq : corrected i F j + sliceField i (channel F) j = delta i (F j) :=
    sub_add_cancel _ _
  rwa [eq] at a

#print axioms Coefficients.pair_corrected
#print axioms correct_cost

end YMCS.Peak.Lattice
