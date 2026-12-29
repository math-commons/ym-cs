import MomentSum
/-!
# A quantitative excess for one product of affine spatial Wilson readings
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


def hit (l r : ℕ) (C : Fin k → Spatial (spatial n m j)) :=
  ∃ S, CapSignal.part (regularGrid m) l n 2 j <
    8 * ThinDisk.testPrice r * (2:ℝ)^k * excess (n:=n) (m:=m) (j:=j) l r C S

theorem hit.wins {C : Fin k → Spatial (spatial n m j)}
    (a : hit (n:=n) (m:=m) (j:=j) l r C) : Wall.wins l n m j (1/ThinDisk.testPrice r) := by
  obtain ⟨S,w⟩ := a
  have p := ThinDisk.testPrice_pos r
  have f := pos_of_mul_pos_right ((signed_nonnegative n m j l).2.trans_lt w) (by positivity)
  apply (passes_iff n m j l).mp
  refine ⟨cell C S,cell_cont C S,fun X => ⟨cell_nn _ _ _,?_⟩,sub_pos.mp f⟩
  rw [← partition C X]
  exact single_le_sum (f:=fun T => cell C T X) (fun _ _ => cell_nn _ _ _) (by simp)

lemma surplus {x y : ℝ} (v : x^2 ≤ ((r:ℝ)+1/4)*y) (a : 0 < y) :
    y < 8 * ThinDisk.testPrice r * (y - (1/ThinDisk.testPrice r)*x^2) := by
  have p := ThinDisk.testPrice_pos r
  rw [mul_sub,show 8 * ThinDisk.testPrice r * (1/ThinDisk.testPrice r * x^2) =
    8*x^2 by field_simp]
  unfold ThinDisk.testPrice
  linarith only [v,a]

theorem find (v : pairBound l n m j ((r:ℝ)+1/4))
    (a : 0 < CapSignal.part (regularGrid m) l n 2 j)
    (C : Fin k → Spatial (spatial n m j)) : hit (n:=n) (m:=m) (j:=j) l r C := by
  let V := (univ : Finset (Fin k)).powerset
  let W := excess (n:=n) (m:=m) (j:=j) l r C
  let Z := CapSignal.part (regularGrid m) l n 2 j
  have g : Z < 8 * ThinDisk.testPrice r * ∑ S ∈ V, W S := by
    unfold V W
    rw [total_excess]
    exact surplus v a
  by_contra! h
  unfold hit at h
  push Not at h
  have d : ∑ S ∈ V, 8*ThinDisk.testPrice r * (2:ℝ)^k * W S ≤ ∑ _ ∈ V, Z :=
    sum_le_sum fun S _ => h S
  have z : V.card = 2^k := by simp [V]
  rw [← mul_sum,sum_const,z,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at d
  linarith only [d,mul_lt_mul_of_pos_left g (by positivity : (0:ℝ) < 2^k)]

#print axioms hit.wins
#print axioms surplus
#print axioms find

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
