import PeakFlatDyadic
/-!
# Signed coordinate paths to each site in a periodic ball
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

lemma Hops.enlarge (e : Hops h s y) (a : s ≤ t) : Hops h t y := by
  obtain ⟨b,c,⟨u,rfl,p⟩,⟨v,rfl,q₀⟩,rfl⟩ := e
  exact ⟨_,_,⟨u,rfl,p.trans a⟩,⟨v,rfl,q₀.trans a⟩,rfl⟩

lemma path_corner (x o : Site M) (a : distSteps o x ≤ n) :
    ∃ b c : Coords (n+1), x-o = corner M b - corner M c := by
  have j (i : Axis) := (distSteps_le o x i).trans a
  let b : Coords (n+1) := fun i =>
    ⟨(x i - o i).valMinAbs.toNat,by have := j i; omega⟩
  let c : Coords (n+1) := fun i =>
    ⟨(-(x i-o i).valMinAbs).toNat,by have := j i; omega⟩
  refine ⟨b,c,?_⟩
  funext i
  have e : ((b i).val:ℤ) - ((c i).val:ℤ) = (x i-o i).valMinAbs := by
    simp only [b,c]
    omega
  have z := congrArg (fun m : ℤ => (m : ZMod (M i).val)) e
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.coe_valMinAbs] at z
  exact z.symm

theorem short_path (hh : 0 < h) (a : radius h o x ≤ r) (hr : h ≤ r) :
    Hops h (6*r) (x-o) := by
  obtain ⟨b,c,e⟩ := path_corner x o le_rfl
  rw [e]
  refine (tent_hops M hh c b).enlarge ?_
  push_cast
  unfold radius at a
  linarith only [a,hr]

#print axioms short_path

end YMCS.Peak.Lattice
