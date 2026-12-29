import PeakHodgeTap
/-!
# A common path representation of the vacuum and covariant kernels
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
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

def liftKernel (paths : Axis → List (Tap Axis)) (U : Field M) (V : Axis → Uniform M)
    (i : Axis) := V i + correction (direct U) V (paths i)

structure Matched (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M))
    (paths : Axis → List (Tap Axis)) (K : ℝ) : Prop where
  price : ∀ i, pathMoment (paths i) ≤ K
  reads : ∀ V, P V = liftKernel paths (blank M) V

theorem Matched.coefficients (f : Matched P paths K) (hh : 0 < h) :
    Coefficients P h (1+2*K) := by
  intro i
  have e : Row (fun V : Axis → Uniform M => V i) h 1 := by
    have z : ∀ w : Uniform M, slide 0 w = w := by intro w; funext x; simp [slide]
    simpa only [z] using row_read i (hops_zero M hh)
  simp only [f.reads]
  exact (e.add (row_correction M hh (paths i))).enlarge
    (by linarith only [f.price i])

theorem Matched.spread (f : Matched P paths K) (U : Field M) (V : Axis → Uniform M) :
    Spread (direct U) V (liftKernel paths U V) K := by
  intro i
  refine ⟨paths i,(moment_le _).trans (f.price i),?_⟩
  rw [liftKernel,add_sub_cancel_left]

lemma correction_bound (U : Field M) (size : ∀ i, ‖F i‖ ≤ 1) (p : List (Tap Axis)) :
    ‖correction (direct U) F p‖ ≤ 2*pathMoment p := by
  induction p with
  | nil => simp [correction,pathMoment]
  | cons a p ih =>
    rw [pathMoment_cons,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul,Real.norm_eq_abs]
    have e := (norm_sub_le (along (direct U) a.path (F a.input)) (F a.input))
    rw [along_norm] at e
    have m₀ : 1 ≤ ((a.path.length:ℝ)+1)^2 :=
      one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [size a.input,m₀,e]) (abs_nonneg _)

theorem Matched.bound (f : Matched P paths K) (U : Field M) (size : ∀ i, ‖F i‖ ≤ 1)
    (i : Axis) : ‖liftKernel paths U F i‖ ≤ 1+2*K := by
  exact (norm_add_le _ _).trans (add_le_add (size i) ((correction_bound U size _).trans
    (mul_le_mul_of_nonneg_left (f.price i) (by norm_num))))

#print axioms Matched.coefficients
#print axioms Matched.spread
#print axioms Matched.bound

end YMCS.Peak.Lattice
