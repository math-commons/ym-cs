import TightCenter

/-!
# Normalized mean and reflected square at the first time extension
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : Span}

lemma extend_number {x y z u : ℝ} (b : 0 ≤ H) (k : u ≤ J) (p : 0 ≤ z)
    (v : 0 ≤ y-x^2) (a : √z ≤ x + √(u*(y-x^2))) :
    H^2*z ≤ (H*x + √(J*(H^2*y-(H*x)^2)))^2 := by
  have c : H*√z ≤ H*x + √(J*(H^2*y-(H*x)^2)) := by
    refine (mul_le_mul_of_nonneg_left a b).trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    conv => lhs; lhs; rw [← Real.sqrt_sq b]
    rw [← Real.sqrt_mul (sq_nonneg H)]
    apply Real.sqrt_le_sqrt
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k v) (sq_nonneg H)).trans_eq
    ring
  have h := pow_le_pow_left₀ (mul_nonneg b (Real.sqrt_nonneg _)) c 2
  rwa [mul_pow,Real.sq_sqrt p] at h

lemma grow_pair (g : Ready P c w) (y : Ready P d w) (e : d.edge w = c.edge w + 1 + pad c d w)
    (b₀ : 0 ≤ H) (h : free_toll l a b c d w ≤ J) :
    free_reading l P a b d H mirror w ≤
      (free_reading l P a b c H {base} w + √(J*(free_reading l P a b c H mirror w -
        (free_reading l P a b c H {base} w)^2)))^2 := by
  have u (j) : Together (a:=slots a.edge w) (b:=slots b.edge w) (r:=c.edge w) (t:=d.edge w)
      (nodes (free_dim3 w a b c) w P j) (nodes (free_dim3 w a b d) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (y.top a b j).symm⟩
  have z := free_relative_square base_front g l a b 1
  simp only [free_reading,one_pow,one_mul] at z
  simp only [free_reading,mirror_size,card_singleton,pow_one]
  exact extend_number b₀ h (norm_nonneg _) (sub_nonneg.mpr z)
    (reflect_center e u (g.margin a b) base_front w l P.labels)

#print axioms extend_number
#print axioms grow_pair

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
