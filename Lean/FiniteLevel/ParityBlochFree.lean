import ParityBlochSpin
/-!
# Exact diagonalization of the free operator with the three seams
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

def diagonal (F : Grid L → Spinor) : Kernel L := Matrix.of fun a b =>
  if a.1 = b.1 then if a.2.1 = b.2.1 then F a.1 a.2.2 b.2.2 else 0 else 0

lemma element_zero (p r : Grid L) : element p r (fun _ _ => 0) = 0 := by
  simp [element]

lemma free_hop (p r : Grid L) (i : Axis) (c d : Color) (s t : Spin) :
    element p r (fun x y => hop 1 i (x,c,s) (y,d,t)) =
      if p = r then if c = d then
        minus i s t * cis (q p i) + plus i s t * cis (-q p i) else 0 else 0 := by
  by_cases e : c = d
  · subst d
    let f := edge (L:=L) i (fun _ => 1)
    have h (x y : Point L) : Torus.shift 1 i x y c c = f x y := by
      simp [Torus.shift,f,edge]
    have k (x y : Point L) : star (f y x) = f y x := by
      simp [f,edge,apply_ite star,WilsonFree.sign_star]
    simp only [hop,h,k,ite_true]
    rw [element_add,element_scale,element_scale,edge_forward,edge_back,coeff_unit]
    by_cases hp : p = r
    · subst r
      simp [minus,plus]
    simp [hp]
  simp [hop,Torus.shift,e,Ne.symm e,element_zero]

lemma free_site (p r : Grid L) (c d : Color) (s t : Spin) :
    element p r (fun x y => if (x,c,s) = (y,d,t) then 2 else 0) =
      if p = r then if c = d then 2 * (1:Spinor) s t else 0 else 0 := by
  have a := transform_entry (1 : Operator (cube L)) p r (c,s) (d,t)
  rw [transform_one,Matrix.one_apply] at a
  have b (x y : Point L) :
      (if (x,c,s) = (y,d,t) then (2:ℂ) else 0) =
        2 * (1 : Operator (cube L)) (x,c,s) (y,d,t) := by
    rw [Matrix.one_apply]
    split <;> simp
  simp_rw [b]
  rw [element_scale,← a,Matrix.one_apply]
  simp only [Prod.mk.injEq]
  by_cases hp : p = r <;> by_cases hc : c = d <;> simp [hp,hc,mul_ite]

theorem transform_free (L : ℕ+) :
    transform (free (cube L)) = diagonal (fun p => YMCS.Terminal.Band.symbol (q p)) := by
  ext ⟨p,c,s⟩ ⟨r,d,t⟩
  rw [transform_entry,diagonal,Matrix.of_apply]
  simp only [free,Torus.dirac,Matrix.of_apply,sub_eq_add_neg]
  rw [element_add,free_site,element_neg,element_sum
    (f:=fun i x y => hop 1 i (x,c,s) (y,d,t))]
  by_cases h : p = r
  · by_cases k : c = d
    · simp only [free_hop,if_pos h,if_pos k,← sub_eq_add_neg,free_spin]
    simp [free_hop,k,h]
  simp [free_hop,h]

#print axioms free_hop
#print axioms transform_free
end YMCS.Curvature.Block.Wilson.Bloch
end
