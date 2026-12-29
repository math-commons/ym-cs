import CloverBounds
/-! Centered observables and reflection Gram matrices at fixed mesh.
Centering always uses the actual torus and the full density. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {ι : Type} [Fintype ι]
variable (e : (N 2).val = r+1+r+1)

theorem link_form (h : 0 ≤ β) (k : ℤ) (F G : ι → Field N → ℂ)
    (w : ∀ i, Continuous (F i)) (v : ∀ j, Continuous (G j))
    (q : ∀ i U, F i (fill (early e U)) = F i U)
    (s : ∀ j U, conj (F j (reflectField U)) = G j U) :
    formPositive (fun i j => expectation β k (fun U => F i U * G j U)) := by
  intro c
  let H (i j : ι) (U : Field N) := c i * conj (c j) * (F i U * G j U)
  have hc (i j) : Continuous (H i j) := continuous_const.mul ((w i).mul (v j))
  have rw₁ (i j) : c i * conj (c j) * expectation β k (fun U => F i U * G j U) =
      expectation β k (H i j) := (factor_out _ _ _ _).symm
  have rw₂ (i) := sum_mean β k (H i) (hc i)
  simp only [rw₁,rw₂]
  rw [sum_mean β k _ (fun i => continuous_finsetSum _ (fun j _ => hc i j))]
  let K := fun U => ∑ i, c i * F i U
  have a : Continuous K := continuous_finsetSum _ fun i _ => continuous_const.mul (w i)
  have b (U) : K (fill (early e U)) = K U := by simp only [K,q]
  refine (positive e h k a b).trans_eq (congrArg (expectation β k) (funext fun U => ?_))
  unfold K
  rw [Finset.sum_mul]
  simp only [map_sum,map_mul,s,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold H
  ring

lemma local_cont (a β : ℝ) (k : ℤ) (p : Label) (x : Site N) :
    Continuous (localQ a β k p x) :=
  ((Y_continuous β x p).sub continuous_const).div_const _

lemma local_real (a β : ℝ) (k : ℤ) (p : Label) (x : Site N) (U : Field N) :
    conj (localQ a β k p x U) = localQ a β k p x U := by
  change star _ = _
  rw [localQ,star_div₀,star_sub,Y_real,target_real,star_pow]
  simp

lemma local_reflected (a β : ℝ) (k : ℤ) (p : Label) (x : Site N) (U : Field N) :
    localQ a β k p x (reflectField U) = parity 2 p * localQ a β k p (reflectSite x) U := by
  have z : target β k p x = parity 2 p * target β k p (reflectSite x) := by
    rw [target_const β k p (reflectSite x) x]
    exact target_parity 2 β k x p
  rw [localQ,reflectField,Y_mirror,Y_rev,localQ,z,← mul_div_assoc,mul_sub]
  rfl

lemma local_patch (a β : ℝ) (k : ℤ) (p : Label) (x : Site N)
    (h : margin r 2 x) (U : Field N) :
    localQ a β k p x (fill (early e U)) = localQ a β k p x U := by
  simp only [localQ,Y,clover,leaf_same e U h]

lemma local_slide (v : Site N) (a β : ℝ) (k : ℤ) (p : Label) (x : Site N) (U : Field N) :
    localQ a β k p x (slide v U) = localQ a β k p (x+v) U := by
  rw [localQ,localQ,Y_slide,target_const β k p x (x+v)]
  rfl

end LinkRP

end YMCS.Marked
end
