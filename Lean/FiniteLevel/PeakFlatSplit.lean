import PeakFlatAverage
/-!
# Every doubled cube is a disjoint union of eight translated cubes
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

abbrev Coords (n : ℕ) := Axis → Fin n

def joinCube (n : ℕ) : Coords 2 × Coords n ≃ Coords (2*n) where
  toFun z i := finProdFinEquiv (z.1 i, z.2 i)
  invFun z := (fun i => (finProdFinEquiv.symm (z i)).1,
    fun i => (finProdFinEquiv.symm (z i)).2)
  left_inv z := by simp
  right_inv z := funext (fun i => finProdFinEquiv.apply_symm_apply (z i))

def tile (M : Shape) (n : ℕ) (a : Coords 2) : Site M :=
  fun i => ((n*(a i).val : ℕ) : ZMod (M i).val)

lemma join_value (a : Coords 2) (b : Coords n) (i : Axis) :
    (joinCube n (a,b) i).val = (b i).val + n*(a i).val := by
  simp [joinCube,finProdFinEquiv,add_comm]

theorem join_place (M : Shape) (a : Coords 2) (b : Coords n) :
    corner M (joinCube n (a,b)) = corner M b + tile M n a := by
  funext i
  rw [Pi.add_apply,corner,join_value,Nat.cast_add]
  rfl

def tentMean (n : ℕ) (w : Uniform M) (x : Site M) :=
  bary (fun a : Coords n => bary (fun b : Coords n => w (x + corner M b - corner M a)))

theorem tent_one (w : Uniform M) (x : Site M) :
    tentMean 1 w x = w x := by
  have e (a b : Coords 1) : x + corner M b - corner M a = x := by
    rw [Subsingleton.elim a b,add_sub_cancel_right]
  simp only [tentMean,e,bary_const]

#print axioms join_place
#print axioms tent_one

end YMCS.Peak.Lattice
