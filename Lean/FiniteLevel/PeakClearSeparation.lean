import PeakClearCurtain
/-!
# Separated face arrays for an interior copy and an exterior copy
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

structure Separated (o : Site M) (h R : ℝ) (F D E : Axis → Uniform M) : Prop where
  core : ∀ i x, radius h o x ≤ R → D i x = F i x
  outside : ∀ i x, R+3 < radius h o x → D i x = 0
  inside : ∀ i x, radius h o x ≤ R+4 → E i x = 0
  exterior : ∀ i x, R+8 < radius h o x → E i x = F i x

lemma same_inside (hh : 0 < h) (sm : h ≤ 1)
    (a : ∀ y i, radius h o y ≤ R+1 → W (y,i) = U (y,i))
    (i : Axis) (x : Site M) (hx : radius h o x ≤ R) : dual W h i x = dual U h i x :=
  same_dual (fun j => a _ _ (by linarith)) (fun j k => a _ _
    (by linarith only [sm,(radius_radial hh o).forward_le hx j])) h i

lemma same_outside (hh : 0 < h) (sm : h ≤ 1)
    (a : ∀ y i, R-1 < radius h o y → W (y,i) = U (y,i))
    (i : Axis) (x : Site M) (hx : R < radius h o x) : dual W h i x = dual U h i x :=
  same_dual (fun j => a _ _ (by linarith)) (fun j k => a _ _
    (by linarith only [hx,sm,(abs_le.mp ((radius_radial hh o).step x j)).1])) h i

theorem separate (hh : 0 < h) (sm : h ≤ 1)
    (a : ∀ y i, radius h o y ≤ R+1 → Y₀ (y,i) = U (y,i))
    (b₀ : ∀ y i, R+2 < radius h o y → Y₀ (y,i) = 1)
    (c₀ : ∀ y i, radius h o y ≤ R+5 → W (y,i) = 1)
    (d₀ : ∀ y i, R+7 < radius h o y → W (y,i) = U (y,i)) :
    Separated o h R (dual U h) (dual Y₀ h) (dual W h) := by
  refine ⟨same_inside hh sm a,?_,?_,same_outside hh sm (fun y i hy => d₀ y i (by linarith))⟩
  · intro i x hx
    rw [← vacuum_dual h x i]
    exact same_outside hh sm (fun y j hy => b₀ y j (by linarith)) i x hx
  intro i x hx
  rw [← vacuum_dual h x i]
  exact same_inside hh sm (fun y j hy => c₀ y j (by linarith)) i x hx

#print axioms same_inside
#print axioms same_outside
#print axioms separate

end YMCS.Peak.Lattice
