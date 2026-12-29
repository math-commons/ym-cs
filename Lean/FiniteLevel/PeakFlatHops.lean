import PeakFlatDouble
/-!
# Signed displacements in the tent and in its dyadic split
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

def Hops (h z : ℝ) (y : Site M) :=
  ∃ a b : Site M, Reach h z a ∧ Reach h z b ∧ y = a - b

lemma Hops.neg (f : Hops h s y) : Hops h s (-y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := f
  exact ⟨b,a,hb,ha,neg_sub a b⟩

lemma Radial.begin_le (f : Radial ρ h) (x : Site M) (ω : List Axis) :
    ρ (x - offset M ω) ≤ ρ x + ω.length * h := by
  induction ω generalizing x with
  | nil => simp [offset]
  | cons i z ih =>
    rw [offset,← sub_sub,List.length_cons]
    push_cast
    have a := f.backward_le (le_refl (ρ x)) i
    change ρ (x - Prediction.d M i) ≤ _ at a
    linarith only [a, ih (x - Prediction.d M i)]

lemma Hops.distance (e : Hops h s y) (f : Radial ρ h) (x : Site M) :
    ρ (x+y) ≤ ρ x + 2*s := by
  obtain ⟨a,b,⟨z,rfl,hz⟩,⟨u,rfl,hu⟩,rfl⟩ := e
  rw [← add_sub_assoc]
  linarith only [hz,hu,f.end_le x z,f.begin_le (x+offset M z) u]

lemma tent_hops (M : Shape) (hh : 0 < h) (a b : Coords n) :
    Hops h (3*(n*h)) (corner M b - corner M a) :=
  ⟨_,_,block_reach hh (mem_image_of_mem _ (mem_univ b)),
    block_reach hh (mem_image_of_mem _ (mem_univ a)),rfl⟩

lemma tile_reach (M : Shape) (hh : 0 < h) (hn : 0 < n) (a : Coords 2) :
    Reach h (6*(n*h)) (tile M n a) := by
  let z : Coords (2*n) := fun i =>
    ⟨n*(a i).val,by have e := Nat.mul_lt_mul_of_pos_left (a i).isLt hn; rw [mul_comm 2 n]; exact e⟩
  have e : 6*(n*h) = 3*(((2*n:ℕ):ℝ)*h) := by push_cast; ring
  rw [e]
  exact block_reach hh (mem_image_of_mem (corner M) (mem_univ z))

theorem split_hops (M : Shape) (hh : 0 < h) (hn : 0 < n) (a b : Coords 2) :
    Hops h (6*(n*h)) (tile M n b - tile M n a) :=
  ⟨_,_,tile_reach M hh hn b,tile_reach M hh hn a,rfl⟩

#print axioms Hops.distance
#print axioms split_hops

end YMCS.Peak.Lattice
