import Fibers
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}

def up (h : Fits M n) (a : Angle M) : form 1 n := fun p =>
  Fin.cases 0 (fun i : Axis => (a (proj h p.1) i).re) (axisEquiv.symm p.2)

def down (h : Fits M n) (u : form 1 n) : Angle M :=
  fun x i => ↑(reduce h (fun X => u (X, coord i.succ)) x)

@[simp] lemma up_zero (h : Fits M n) (a : Angle M) (X : Big n) : up h a (X,coord 0) = 0 := by
  unfold up
  dsimp only
  rw [← coord_map, Equiv.symm_apply_apply]; rfl

@[simp] lemma up_space (h : Fits M n) (a : Angle M) (X : Big n) (i : Axis) :
    up h a (X,coord i.succ) = (a (proj h X) i).re := by
  unfold up
  dsimp only
  rw [← coord_map, Equiv.symm_apply_apply]; rfl

lemma down_up (h : Fits M n) {a : Angle M} (ha : Schur.RealField a) : down h (up h a) = a := by
  refine Eq.trans ?_ ha
  funext x i
  simp only [down, reduce, up_space,
    show ∀ X : Fiber h x, proj h X.val = x from fun X => X.property,avg_const, Schur.re]

lemma down_sub (h : Fits M n) (a b : form 1 n) : down h (a-b) = down h a - down h b := by
  funext x i; simp only [down,reduce,Pi.sub_apply,avg_sub,Complex.ofReal_sub]

lemma up_sub (h : Fits M n) (a b : Angle M) : up h (a-b) = up h a - up h b := by
  funext ⟨X,i⟩
  obtain ⟨i,rfl⟩ := axisEquiv.surjective i
  cases i using Fin.cases <;> simp [Pi.sub_apply]

lemma up_grad (h : Fits M n) (φ : Site M → ℂ) :
    up h (grad (Prediction.d M) φ) = d 0 n *ᵥ (fun X => (φ (proj h X.1)).re) := by
  funext ⟨X,i⟩
  obtain ⟨i,rfl⟩ := axisEquiv.surjective i
  cases i using Fin.cases <;> simp [d_sites,grad,time,spatial]

lemma separate {r : ℕ} (u : form r n) :
    u ⬝ᵥ u = ∑ i, ∑ X, u (X,i) ^ 2 := by
  rw [dotProduct,Fintype.sum_prod_type,sum_comm]; simp only [sq]

lemma edges (u : form 1 n) : u ⬝ᵥ u =
    (∑ X, u (X,coord 0) ^ 2) + ∑ i : Axis, ∑ X, u (X,coord i.succ)^2 := by
  rw [separate, ← Equiv.sum_comp axisEquiv,Fin.sum_univ_succ]; rfl

lemma edges_low (h : Fits M n) (u : form 1 n) :
    copies h * Schur.links (down h u) ≤ u ⬝ᵥ u := by
  rw [edges, Schur.links, mul_sum]
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _)
  refine sum_le_sum fun i _ => ?_
  simp only [down,Complex.normSq_ofReal, ← sq]
  exact jensen h (fun X => u (X,coord i.succ))

lemma edges_high (h : Fits M n) (a : Angle M) :
    up h a ⬝ᵥ up h a ≤ copies h * Schur.links a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Schur.links_re a) (copies_pos h).le)
  rw [edges, Schur.links, mul_sum]
  simp only [up_zero,ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow, sum_const_zero, zero_add,
    up_space,Schur.re,Complex.normSq_ofReal, ← sq]
  exact le_of_eq (sum_congr rfl fun i _ => repeated h (fun x => (a x i).re ^ 2))

def pair (i j : Axis) (e : i < j) : YM.Lattice.PlaqAxes :=
  ⟨(i.succ,j.succ),Fin.succ_lt_succ_iff.mpr e⟩

def mixed (i : Axis) : YM.Lattice.PlaqAxes := ⟨(0,i.succ),Fin.succ_pos i⟩

def six : Fin 6 → YM.Lattice.PlaqAxes :=
  ![mixed 0,mixed 1,mixed 2,pair 0 1 (by decide),pair 0 2 (by decide),pair 1 2 (by decide)]

def sixEquiv : Fin 6 ≃ YM.Lattice.PlaqAxes :=
  Equiv.ofBijective six (by decide)
def plane (i j : Axis) (e : i < j) := plaquette (pair i j e)

lemma curl_up (h : Fits M n) (u : Angle M) (X : Big n) (i j : Axis) (e : i < j) :
    (d 1 n *ᵥ up h u) (X,plane i j e) =
      (curl (Prediction.d M) u (proj h X) i j).re := by
  simp only [plane,d_plaquettes,pair,up_space,map_add,spatial,curl,Complex.sub_re,Complex.add_re]
  ring

lemma curl_zero (h : Fits M n) (u : Angle M) (X : Big n) (i : Axis) :
    (d 1 n *ᵥ up h u) (X,plaquette (mixed i)) = 0 := by
  simp [d_plaquettes,mixed,map_add,time]

lemma curl_down (h : Fits M n) (u : form 1 n) (x : Site M) (i j : Axis) (e : i < j) :
    curl (Prediction.d M) (down h u) x i j =
      ↑(reduce h (fun X => (d 1 n *ᵥ u) (X,plane i j e)) x) := by
  simp only [plane,d_plaquettes,pair,curl,down]
  have t (a b : Axis) :=
    translated h (fun X => u (X,coord a.succ)) x (YM.Lattice.step b.succ)
  simp only [spatial] at t
  unfold reduce at t
  simp only [reduce,avg_sub,t, Complex.ofReal_sub]
  abel

def sliceSq (u : form 2 n) (p : TypeFace 2) := ∑ X, u (X,p) ^ 2
def planes (u : form 2 n) :=
  sliceSq u (plane 0 1 (by decide)) + sliceSq u (plane 0 2 (by decide)) +
    sliceSq u (plane 1 2 (by decide))

lemma six_planes (u : form 2 n) :
    u ⬝ᵥ u = (∑ i : Axis, sliceSq u (plaquette (mixed i))) + planes u := by
  rw [separate,← Equiv.sum_comp plaqEquiv,← Equiv.sum_comp sixEquiv]
  change (∑ i : Fin 6, sliceSq u (plaquette (six i))) = _
  simp only [Axis,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,planes]
  change sliceSq u (plaquette (mixed 0)) + (sliceSq u (plaquette (mixed 1)) +
    (sliceSq u (plaquette (mixed 2)) + (sliceSq u (plane 0 1 (by decide)) +
    (sliceSq u (plane 0 2 (by decide)) + sliceSq u (plane 1 2 (by decide)))))) = _
  simp only [add_assoc]
  rfl

def axisSq (a : Angle M) (i j : Axis) := ∑ x, Complex.normSq (curl (Prediction.d M) a x i j)

lemma three (a : Angle M) : Schur.faces a = axisSq a 0 1 + axisSq a 0 2 + axisSq a 1 2 := by
  have sym (i j : Axis) : axisSq a i j = axisSq a j i := by
    refine sum_congr rfl fun x _ => ?_
    rw [show curl (Prediction.d M) a x i j = -curl (Prediction.d M) a x j i by unfold curl; ring,
      Complex.normSq_neg]
  have diag (i : Axis) : axisSq a i i = 0 := by
    exact sum_eq_zero fun x _ => by rw [show curl (Prediction.d M) a x i i = 0 by unfold curl; ring,
      map_zero]
  change (∑ i, ∑ j, axisSq a i j) / 2 = _
  simp only [Axis,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,diag]
  change (0 + (axisSq a 0 1 + axisSq a 0 2) +
    (axisSq a 1 0 + (0 + axisSq a 1 2) + (axisSq a 2 0 + axisSq a 2 1))) / 2 = _
  rw [sym 1 0,sym 2 0,sym 2 1]
  ring
lemma seed_low (h : Fits M n) (u : form 1 n) :
    copies h * Schur.faces (down h u) ≤ cost4 1 u := by
  have one (i j : Axis) (e : i < j) :
      copies h * axisSq (down h u) i j ≤ sliceSq (d 1 n *ᵥ u) (plane i j e) := by
    unfold axisSq
    simp only [curl_down h u _ i j e,Complex.normSq_ofReal, ← sq]
    exact jensen h (fun X => (d 1 n *ᵥ u) (X,plane i j e))
  rw [face_value,one_mulVec,six_planes,three,mul_add,mul_add]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (add_le_add (add_le_add (one _ _ _) (one _ _ _)) (one _ _ _))

lemma seed_up (h : Fits M n) (a : Angle M) :
    cost4 1 (up h a) ≤ copies h * Schur.faces a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Schur.faces_re a) (copies_pos h).le)
  have one (i j : Axis) (e : i < j) :
      sliceSq (d 1 n *ᵥ up h a) (plane i j e) = copies h * axisSq (Schur.re a) i j := by
    have b (x : Site M) : curl (Prediction.d M) (Schur.re a) x i j =
        ↑(curl (Prediction.d M) a x i j).re := by simp [Schur.re,curl]
    simp only [sliceSq,curl_up,axisSq,b,Complex.normSq_ofReal, ← sq]
    exact repeated h (fun x => (curl (Prediction.d M) a x i j).re ^ 2)
  have t (i : Axis) : sliceSq (d 1 n *ᵥ up h a) (plaquette (mixed i)) = 0 := by
    simp [sliceSq,curl_zero]
  rw [face_value,one_mulVec,six_planes,three,mul_add,mul_add]
  simp only [t,sum_const_zero,zero_add,planes,one,le_refl]

end YMCS.Descent
