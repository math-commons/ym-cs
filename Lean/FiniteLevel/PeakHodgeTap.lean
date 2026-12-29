import PeakHodgePath
/-!
# The second path moment controls the entire correction row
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

def pathMoment (p : List (Tap Axis)) :=
  (p.map fun a => |a.weight| * ((a.path.length:ℝ)+1)^2).sum

lemma pathMoment_cons (a : Tap Axis) (p : List (Tap Axis)) :
    pathMoment (a::p) = |a.weight| * ((a.path.length:ℝ)+1)^2 + pathMoment p := rfl

lemma moment_le (p : List (Tap Axis)) : moment p ≤ pathMoment p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) a.path.length]) (abs_nonneg _)) ih

lemma Row.scale (f : Row A₀ h K) (a : ℝ) :
    Row (fun V => a • A₀ V) h (|a| * K) := by
  obtain ⟨n,i,y,L,c,p,v,z,d⟩ := f
  refine row_make i y L (fun k => a*c k) p v ?_ ?_
  · simp only [abs_mul,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left z (abs_nonneg _)
  intro V
  simp only [d,smul_sum,smul_smul]

lemma row_path (M : Shape) (hh : 0 < h) (a : Tap Axis) :
    Row (fun V => along (direct (blank M)) a.path (V a.input)) h
      (((a.path.length:ℝ)+1)^2) := by
  obtain ⟨x,e,f⟩ := flat_path M hh a.path
  refine row_make (fun _ : Unit => a.input) (fun _ => x) (fun _ => a.path.length+1)
    (fun _ => 1) (fun _ => le_add_of_nonneg_left (by positivity)) (fun _ => e) ?_ ?_
  · simp
  intro V
  simp [f]

theorem row_correction (M : Shape) (hh : 0 < h) (p : List (Tap Axis)) :
    Row (fun V => correction (direct (blank M)) V p) h (2*pathMoment p) := by
  induction p with
  | nil =>
    refine row_make (fun _ : Empty => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => le_rfl) (fun j => nomatch j) ?_ ?_
    · simp [pathMoment]
    intro V
    simp [correction]
  | cons a p ih =>
    have e : Row (fun V : Axis → Uniform M => V a.input) h 1 := by
      have f : ∀ w : Uniform M, slide 0 w = w := by intro w; funext x; simp [slide]
      simpa only [f] using row_read a.input (hops_zero M hh)
    refine ((((row_path M hh a).sub e).scale a.weight).add ih).enlarge ?_
    rw [pathMoment_cons]
    have v := mul_le_mul_of_nonneg_left
      (show 1 ≤ ((a.path.length:ℝ)+1)^2 by exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))) (abs_nonneg a.weight)
    linarith only [v]

#print axioms moment_le
#print axioms row_correction

end YMCS.Peak.Lattice
