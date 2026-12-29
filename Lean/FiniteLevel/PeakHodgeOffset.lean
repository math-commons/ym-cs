import PeakHodgeMake
/-!
# Move a whole row by one step at bounded second-moment cost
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

lemma Reach.add (p : Reach h r x) (q₀ : Reach h s y) : Reach h (r+s) (x+y) := by
  obtain ⟨z,rfl,a⟩ := p
  obtain ⟨u,rfl,b⟩ := q₀
  refine ⟨z++u,offset_append _ _ _,?_⟩
  rw [List.length_append,Nat.cast_add,add_mul]
  exact add_le_add a b

lemma Hops.add (p : Hops h r x) (q₀ : Hops h s y) : Hops h (r+s) (x+y) := by
  obtain ⟨a,b,f,g,rfl⟩ := p
  obtain ⟨c,d,u,v,rfl⟩ := q₀
  exact ⟨_,_,f.add u,g.add v,by abel⟩

lemma hops_zero (M : Shape) (hh : 0 < h) : Hops h h (0 : Site M) := by
  have a : Reach h h (0 : Site M) := ⟨[],rfl,by simpa using hh.le⟩
  exact ⟨_,_,a,a,(sub_self _).symm⟩

lemma hops_step (M : Shape) (hh : 0 < h) (i : Axis) :
    Hops h h (Prediction.d M i) := by
  have a : Reach h h (0 : Site M) := ⟨[],rfl,by simpa using hh.le⟩
  have b : Reach h h (Prediction.d M i) := ⟨[i],by simp [offset],by simp⟩
  exact ⟨_,_,b,a,(sub_zero _).symm⟩

theorem Row.move (f : Row A₀ h K) (z : Hops h h x) :
    Row (fun V => slide x (A₀ V)) h (4*K) := by
  obtain ⟨n,i,y,L,a,p,v,w,d⟩ := f
  refine row_make i (fun j => x+y j) (fun j => 1+L j) a ?_ ?_ ?_ ?_
  · intro j
    linarith only [p j]
  · intro j
    rw [mul_add,mul_one]
    exact z.add (v j)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have q₀ : (1+L j)^2 ≤ 4*(L j)^2 := by nlinarith only [p j]
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left q₀ (abs_nonneg _)
  intro V
  funext u
  simp only [d,slide,Finset.sum_apply,Pi.smul_apply,add_assoc]

#print axioms Hops.add
#print axioms Row.move

end YMCS.Peak.Lattice
