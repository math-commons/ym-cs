import PeakHodgeFlat
/-!
# Correcting a derivative by the divergence gives an exact field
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

def channel (F : Axis → Uniform M) := ∑ i, delta i (F i)
def sliceField (i : Axis) (w : Uniform M) : Axis → Uniform M :=
  fun j => if j = i then w else 0

def corrected (i : Axis) (F : Axis → Uniform M) :=
  jumped (Prediction.d M i) F - sliceField i (channel F)

def exactField (F : Axis → Uniform M) :=
  ∃ B : Axis → Axis → Uniform M, (∀ i j, B i j = -B j i) ∧
    ∀ j, F j = ∑ k, delta k (B k j)

lemma correction_at (F : Axis → Uniform M) (i j : Axis) :
    corrected i F j = delta i (F j) - (if j=i then channel F else 0) := rfl

lemma delta_sub (i : Axis) (w u : Uniform M) :
    delta i (w-u) = delta i w - delta i u := by
  funext x
  simp only [delta,jump,Pi.sub_apply]
  abel

lemma delta_zero (i : Axis) : delta i (0 : Uniform M) = 0 := by
  funext x
  simp [delta,jump]

theorem corrected_exact (i : Axis) (F : Axis → Uniform M) :
    exactField (corrected i F) := by
  let B (k j : Axis) := sliceField i (F j) k - sliceField i (F k) j
  refine ⟨B,fun j k => (neg_sub _ _).symm,?_⟩
  intro j
  simp only [B,delta_sub,sum_sub_distrib,sliceField,correction_at]
  have e (k : Axis) :
      delta k (if k = i then F j else 0) = if k = i then delta i (F j) else 0 := by
    split
    · subst k; rfl
    · exact delta_zero _
  simp only [e,sum_ite_eq',mem_univ,if_true]
  by_cases a : j = i <;> simp [a,channel,delta_zero]

#print axioms corrected_exact

end YMCS.Peak.Lattice
