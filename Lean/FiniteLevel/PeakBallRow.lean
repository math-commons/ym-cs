import PeakBallFar
/-!
# A constant coefficient row with a finite second moment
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
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M}

def Row (A : (Axis → Uniform M) → Uniform M) (h K : ℝ) :=
  ∃ (n : ℕ) (i : Fin n → Axis) (y : Fin n → Site M) (L a : Fin n → ℝ),
    (∀ j, 1 ≤ L j) ∧ (∀ j, Hops h (h*L j) (y j)) ∧
    (∑ j, |a j| * (L j)^2) ≤ K ∧
    ∀ F, A F = ∑ j, (a j) • slide (y j) (F (i j))

def maskedField (h : ℝ) (o : Site M) (R : ℝ) (F : Axis → Uniform M) :=
  fun i => mask h o R (F i)

def jumped (y : Site M) (F : Axis → Uniform M) :=
  fun i => jump y (F i)

theorem Row.commutes (q₀ : Row A₀ h K) (y : Site M) (F : Axis → Uniform M) :
    A₀ (jumped y F) = jump y (A₀ F) := by
  obtain ⟨_,i,z,_,a,_,_,_,d⟩ := q₀
  funext x
  simp only [d,jump,Finset.sum_apply,Pi.smul_apply,slide,jumped,smul_sub,sum_sub_distrib,
    add_right_comm x y]

theorem Row.cross (q₀ : Row A₀ h K) (hh : 0 < h) (hr : h ≤ r) (a : r ≤ R) (d : R ≤ 61*r)
    (f : ∀ i x, ‖F i x‖ ≤ 2) (local₀ : ∀ i, localNorm h o (2*R+2*r) (F i) ≤ b) :
    whole h (A₀ (maskedField h o R F) - mask h o R (A₀ F)) ≤ K * crossingCost h r b := by
  obtain ⟨n,i,y,L,c,p,e,w,v⟩ := q₀
  have eq : A₀ (maskedField h o R F) - mask h o R (A₀ F) =
      ∑ j, c j • crossing h o R (y j) (F (i j)) := by
    rw [v,v,map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [map_smul,crossing,smul_sub]; rfl
  rw [eq]
  have bp := (local_nonneg hh _ _ _).trans (local₀ 0)
  have wp := crossing_pos hh (hh.trans_le hr) bp
  refine (whole_sum _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right w wp))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [whole_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((e j).crossing_le hh hr a d (p j) (f _) (local₀ _)) (abs_nonneg _)

#print axioms Row.commutes
#print axioms Row.cross

end YMCS.Peak.Lattice
