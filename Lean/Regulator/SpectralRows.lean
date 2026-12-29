import PowerRows
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Spatial decay from a Hilbert space estimate

Use two bounds on a whole matrix power. Only the Hilbert space
bound has to be a contraction. The absolute row bound can be large.
-/

namespace YMCS.SpectralRows
open KernelRows SpatialCost AbsoluteSeries Real UniformSpace
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem choosePower {B θ q : ℝ} (b : 0 < B) (t : 0 ≤ θ) (l : θ < q) :
    ∃ k : ℕ, B * θ^k ≤ q^(k+1) := by
  have hq := lt_of_le_of_lt t l
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hq b) ((div_lt_one hq).mpr l)
  rw [div_pow,div_lt_div_iff₀ (pow_pos hq _) b] at hk
  exact ⟨k, by rw [pow_succ',mul_comm B]; exact hk.le⟩

theorem interpolate {B θ q r d z : ℝ} {k : ℕ}
    (b : 0 ≤ B) (t : 0 ≤ θ) (u : 0 ≤ q) (hz : 0 ≤ z)
    (l : B * θ^k ≤ q^(k+1)) (n : ℕ)
    (hilbert : z ≤ θ^n)
    (row : exp ((k+1:ℝ)*(2*r)*d)*z ≤ B^n) :
    exp (r*d)*z ≤ exp (-r*d)*q^n := by
  have h : exp (2*r*d)*z ≤ q^n := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity)
    calc
      _ = (exp ((k+1:ℝ)*(2*r)*d)*z)*z^k := by
        rw [mul_pow,← exp_nat_mul,Nat.cast_succ,pow_succ' z k]
        ring_nf
      _ ≤ B^n*(θ^n)^k := mul_le_mul row (pow_le_pow_left₀ hz hilbert k)
        (pow_nonneg hz _) (by positivity)
      _ = (B*θ^k)^n := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm n]
      _ ≤ _ := by
        rw [← pow_mul,mul_comm n,pow_mul]
        exact pow_le_pow_left₀ (by positivity) l _
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (-r*d)).le
  rw [← mul_assoc,← exp_add,show -r*d+2*r*d=r*d by ring] at hh
  exact hh

variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]

theorem entryBound (F : Matrix I I ℂ) (i j : I) : ‖F i j‖ ≤ ‖F‖ := by
  let x : EuclideanSpace ℂ I := PiLp.single 2 j 1
  have h := F.l2_opNorm_mulVec x
  have hx : ‖x‖ = 1 := by rw [PiLp.norm_single,norm_one]
  rw [hx,mul_one] at h
  have p := (PiLp.norm_apply_le _ i).trans h
  change ‖(Matrix.mulVec F (Pi.single j (1:ℂ))) i‖ ≤ _ at p
  simpa [Matrix.mulVec_single] using p

def embed (M : Type*) [AddCommMonoid M] (F : Matrix I I ℂ) :
    Matrix I I (A M) := F.map (algebraMap ℂ (A M))

theorem constEntry (z : ℂ) : algebraMap ℂ (A M) z = atom 0 z := by
  rw [Algebra.algebraMap_eq_smul_one,← Completion.coe_one,← Completion.coe_smul]
  simp [atom,AddMonoidAlgebra.one_def]

theorem atPower (F : Matrix I I ℂ) (i j : I) (n : ℕ) :
    (embed M F ^ n) i j = atom 0 ((F^n) i j) := by
  rw [embed,← Matrix.map_pow,Matrix.map_apply,constEntry]

variable {Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (s : J → Y) {r B θ q C : ℝ} {k : ℕ}

omit [DecidableEq I] in
theorem initial (hr : 0 ≤ r) (F : Matrix I I ℂ)
    (hF : ∀ i, ∑ j, exp (r * dist (p i) (p j)) * ‖F i j‖ ≤ B) :
    Rows (actual p s hr) (embed _ F) B := by
  intro i
  simp only [embed,Matrix.map_apply,constEntry,atomCost,atZero]
  exact hF i

theorem entire [Nonempty I] (hr : 0 ≤ r) (F : Matrix I I ℂ) (b : 0 ≤ B)
    (op : ‖F‖ ≤ θ) (u : 0 ≤ q) (l : B * θ^k ≤ q^(k+1))
    (hF : ∀ i, ∑ j, exp ((k+1:ℝ)*(2*r) * dist (p i) (p j)) * ‖F i j‖ ≤ B)
    (shell : ∀ i, ∑ j, exp (-r * dist (p i) (p j)) ≤ C) (n : ℕ) :
    Rows (actual p s hr) ((embed _ F)^n) (C*q^n) := by
  have h := power (initial p s (by positivity) F hF) b n
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shell i) (pow_nonneg u n))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have a := atEntry h i j
  rw [atPower,atomCost,atZero] at a ⊢
  have nn := (norm_nonneg F).trans op
  exact interpolate b nn u (norm_nonneg _) l n
    ((entryBound _ i j).trans ((norm_pow_le F n).trans (pow_le_pow_left₀ (norm_nonneg _) op n))) a

theorem analytic [Nonempty I] (hr : 0 ≤ r) (F : Matrix I I ℂ) (b : 0 ≤ B)
    (op : ‖F‖ ≤ θ) (u : 0 ≤ q) (l : B * θ^k ≤ q^(k+1))
    (hF : ∀ i, ∑ j, exp ((k+1:ℝ)*(2*r) * dist (p i) (p j)) * ‖F i j‖ ≤ B)
    (c : 0 ≤ C) (shell : ∀ i, ∑ j, exp (-r * dist (p i) (p j)) ≤ C)
    {E : Matrix I I (A (J →₀ ℕ))} {ε : ℝ} (nn : 0 ≤ ε)
    (small : Rows (actual p s hr) E ε) (lt : q+C*ε < 1)
    (f : ℕ → ℝ) (coef : ∀ n, |f n| ≤ 1) :
    ∃ V, HasSum (fun n => f n • (embed _ F + E)^n) V ∧
         Rows (actual p s hr) V (C*(1-(q+C*ε))⁻¹) :=
  PowerRows.functions c u nn (entire p s hr F b op u l hF shell) small lt f coef

end
end YMCS.SpectralRows
