import WilsonRatio

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}
variable {K : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}

def framed (g : Frames N) (D : Kernel N) := Torus.diagonal g * D * Torus.diagonal g⁻¹

lemma framed_mul (g : Frames N) (D E : Kernel N) :
    framed g (D*E) = framed g D * framed g E := by
  have h := _root_.mul_eq_one_comm.mp (Torus.diagonal_inverse g)
  unfold framed
  simp only [mul_assoc]
  rw [← mul_assoc (Torus.diagonal g⁻¹) (Torus.diagonal g),h,one_mul]

lemma framed_one (g : Frames N) : framed g 1 = 1 := by
  rw [framed,mul_one,Torus.diagonal_inverse]

lemma framed_pow (g : Frames N) (D : Kernel N) (n : ℕ) :
    framed g (D^n) = framed g D ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,framed_one]
  | succ n h => rw [pow_succ,pow_succ,framed_mul,h]

lemma framed_residual (g : Frames N) (D : Kernel N) :
    framed g (1-D) = 1 - framed g D := by
  rw [framed,mul_sub,sub_mul,mul_one,Torus.diagonal_inverse]
  rfl

lemma frame_compare {U W : Field N} (g : Frames N) {D E L : Kernel N}
    (e : dirac U * (1-D) = dirac W)
    (f : dirac (rotate g U) * (1-E) = dirac (rotate g W))
    (l : L * dirac (rotate g U) = 1) : E = framed g D := by
  have a := congrArg (framed g) e
  rw [framed_mul,framed_residual] at a
  rw [dirac_rotated,dirac_rotated] at f
  rw [dirac_rotated] at l
  change L * framed g (dirac U) = 1 at l
  have k := congrArg (L * ·) (f.trans a.symm)
  change L * (framed g (dirac U) * (1-E)) =
    L * (framed g (dirac U) * (1-framed g D)) at k
  rw [← mul_assoc,← mul_assoc,l,one_mul,one_mul] at k
  exact sub_right_inj.mp k

def traceAt (x : Site N) (D : Kernel N) := ∑ a : Color × Spin, D (x,a) (x,a)

lemma frame_trace (g : Frames N) (x : Site N) (D : Kernel N) :
    traceAt x (framed g D) = traceAt x D := by
  have eq (A : Kernel N) : traceAt x A = ∑ s, (cell A x x s s).trace := by
    rw [traceAt,Fintype.sum_prod_type,sum_comm]
    rfl
  rw [eq,eq]
  apply sum_congr rfl
  intro s _
  rw [framed,diagonal_right,diagonal_left,Pi.inv_apply,conjugated_trace]

lemma root_sum {X : Coeff N J} {q : ℝ} (v : Value (J →₀ ℕ)) (x : Site N)
    (h : Rows (actual site p hr) X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    HasSum (fun n : ℕ => TraceSeries.coeff n • traceAt x (ev v X ^ (n+1)))
      (-evaluate v (root X x)) := by
  have a := (TraceSeries.sum_log h lo hi).1
  have t (i : State N) :
      HasSum (fun n : ℕ => TraceSeries.coeff n • (ev v X ^ (n+1)) i i)
        (evaluate v (TraceSeries.logs X i i)) := by
    have r : HasSum (fun n => TraceSeries.coeff n • (X^(n+1)) i i)
        (TraceSeries.logs X i i) := by
      have t := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a i)) i
      simpa only [HasSum,Matrix.sum_apply,Matrix.smul_apply] using t
    have e := (Evaluation.test v).hasSum r
    have pw (m : ℕ) : (ev v X ^ m) = ev v (X ^ m) := (map_pow (evaluate v).mapMatrix X m).symm
    simp only [pw,ev,Matrix.map_apply,← map_smul]
    exact e
  simp only [root,map_sum,map_neg,sum_neg_distrib,neg_neg,traceAt,Finset.smul_sum]
  exact hasSum_sum fun i _ => t (x,i)


end
end YMCS.Torus.WilsonFree
