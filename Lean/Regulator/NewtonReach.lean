import NewtonOrder
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}

def bandIndex (R L F : ℝ) (t : ℕ) := R*F ≤ t ∧ (t:ℝ) ≤ L*F

lemma locate (a : 0 < R) (b : 2*R ≤ L) (e : 0 < F)
    (h : R*F/32 ≤ (k:ℝ)*r) (w : (k:ℝ)*r ≤ R*F/16)
    (v : L*F < (n:ℝ)) (x : (n:ℝ) ≤ (L+R/32)*F) :
    ∃ u q : ℕ, 0 < u ∧ bandIndex R L F u ∧ u+2*k*r ≤ q ∧ q+3*k*r = n ∧
      ∀ j, j ≤ 2*k → bandIndex R L F (q+j*r) := by
  have d := mul_le_mul_of_nonneg_right b e.le
  have y := mul_pos a e
  have t : 5*k*r < n := by
    exact_mod_cast (show 5*(k:ℝ)*r < n by linarith only [w,d,y,v])
  let u := n-5*k*r
  let q := u+2*k*r
  have g : (u:ℝ) + 5*k*r = n := by
    exact_mod_cast (show u+5*k*r = n from Nat.sub_add_cancel t.le)
  have j₀ : R*F ≤ u := by linarith only [g,d,w,v,y]
  have j₁ : (u:ℝ) ≤ L*F := by linarith only [h,x,g,y]
  refine ⟨u,q,Nat.sub_pos_of_lt t,⟨j₀,j₁⟩,le_rfl,?_,?_⟩
  · unfold q
    rw [add_assoc,show 2*k*r+3*k*r=5*k*r by ring]
    exact Nat.sub_add_cancel t.le
  intro j l
  have r₀ : (j:ℝ)*r ≤ 2*k*r := by exact_mod_cast Nat.mul_le_mul_right r l
  unfold bandIndex q
  push_cast
  constructor
  · exact j₀.trans (by have z : 0 ≤ (2:ℝ)*k*r := by positivity
                       have z' : 0 ≤ (j:ℝ)*r := by positivity
                       linarith)
  linarith only [h,g,x,r₀]

end
end YMCS.Torus.ShortTrace
