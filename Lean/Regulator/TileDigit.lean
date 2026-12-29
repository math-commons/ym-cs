import TileBlur
import TorusFourier
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Schur.Estimate YMCS.TreeQuotient YMCS.TreeQuotient.Wave
variable (k : ℕ+)

theorem digit_card : Fintype.card (Residue k) = k.val^3 := by
  simp [Residue,Axis]

theorem tile_bijective (M : Shape) :
    Function.Bijective (fun p : Site M × Residue k =>
      start k p.1 + vec (d (fine k M)) p.2) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
  · intro x
    refine ⟨(parent k M x,residue k M x),?_⟩
    have h := endpoint (l := k) (M := M) x
    rw [tree,ordered_offset] at h
    simpa only [vec,residue,Pi.zero_apply,zero_smul,sub_zero] using h
  · rw [Fintype.card_prod,digit_card,volume_scale,mul_comm]

theorem digit_sum (f : Site (fine k M) → ℝ) (v : Site (fine k M)) :
    (∑ y : Site M, ∑ r : Residue k,
      f (start k y + vec (d (fine k M)) r + v)) = ∑ x, f x := by
  let e := Equiv.ofBijective _ (tile_bijective k M)
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (e.trans (Equiv.addRight v)) f

abbrev Three (k : ℕ+) := Residue k × Residue k × Residue k

theorem seed_sum (f : Site (fine k M) → ℝ) :
    (∑ y : Site M, ∑ r : Seeds k,
      f (start k y + four (d (fine k M)) r)) =
        (Fintype.card (Three k):ℝ) * ∑ x, f x := by
  let G (y : Site M) (r : Residue k × Three k) :=
    f (start k y + four (d (fine k M)) r)
  have h (y : Site M) : ∑ r, G y r = ∑ s : Three k, ∑ t : Residue k, G y (t,s) := by
    rw [Fintype.sum_prod_type,sum_comm]
  change (∑ y : Site M, ∑ r, G y r) = _
  simp_rw [h]
  rw [sum_comm]
  rw [show (Fintype.card (Three k):ℝ) * ∑ x, f x =
    ∑ _ : Three k, ∑ x, f x by rw [sum_const,card_univ,nsmul_eq_mul]]
  apply sum_congr rfl
  intro s _
  let D := d (fine k M)
  let v := vec D s.1 + vec (-D) s.2.1 + vec (-D) s.2.2
  refine Eq.trans ?_ (digit_sum k f v)
  simp only [G,four,v,D,add_assoc]

end
end YMCS.Torus.Squares
