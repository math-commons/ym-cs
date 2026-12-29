import PeakHodgeOffset
/-!
# Explicit row bounds for every frozen residual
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

theorem row_read (i : Axis) (z : Hops h h x) :
    Row (fun V => slide x (V i)) h 1 := by
  refine row_make (fun _ : Unit => i) (fun _ => x) (fun _ => 1) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => by rw [mul_one]; exact z) ?_ ?_
  · simp
  intro V
  simp

lemma Row.sub {B₀ : (Axis → Uniform M) → Uniform M}
    (f : Row A₀ h K) (g : Row B₀ h G) :
    Row (fun V => A₀ V - B₀ V) h (K+G) := by
  simpa only [sub_eq_add_neg] using f.add g.neg

lemma delta_row (M : Shape) (hh : 0 < h) (i : Axis) :
    Row (fun V : Axis → Uniform M => delta i (V i)) h 2 := by
  have e (V : Axis → Uniform M) : slide 0 (V i) = V i := by
    funext x
    simp [slide]
  have p := (row_read i (hops_step M hh i)).sub (row_read i (hops_zero M hh))
  rw [show (1:ℝ)+1=2 by norm_num] at p
  simp only [e] at p
  exact p

theorem channel_row (M : Shape) (hh : 0 < h) : Row (channel (M:=M)) h 6 := by
  have z := ((delta_row M hh 0).add (delta_row M hh 1)).add (delta_row M hh 2)
  rw [show (2:ℝ)+2+2=6 by norm_num] at z
  unfold channel
  simp only [Fin.sum_univ_three]
  exact z

lemma Coefficients.star (f : Coefficients P h K) (hh : 0 < h) (i j : Axis) :
    Row (fun V => deltaStar i (P V j)) h (4*K+K) :=
  ((f j).move (hops_step M hh i).neg).sub (f j)

theorem Coefficients.frozen_rows (f : Coefficients P h K) (hh : 0 < h)
    (hk : 0 ≤ K) (i : Channels) : Row (frozen P i) h (6+10*K) := by
  rcases i with _|⟨u,v⟩
  · exact (channel_row M hh).enlarge (by linarith)
  exact ((f.star hh u v).sub (f.star hh v u)).enlarge (by linarith)

#print axioms channel_row
#print axioms Coefficients.frozen_rows

end YMCS.Peak.Lattice
