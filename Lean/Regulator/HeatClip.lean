import HeatGeometry
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

/-- The radial test at clipping radius exp(x) costs O(exp(x)).
A fourth moment gives an L² clipping error of order exp(-x). -/
theorem clipped {x y E L : ℝ} (P : Cell I J (exp (-(x+x))))
    {d : ℕ → ℝ} {a : ℕ → I → ℝ}
    (k : 0 < K) (p : 0 ≤ C) (h : Updates P C K d a)
    (clip : y ≤ d 0 + E / exp x)
    (lip : cost P (a 0) ≤ L*exp x) :
    y ≤ (4*C*L+E)*exp (-x) := by
  have z := bias k p h
  have b := z.trans (mul_le_mul_of_nonneg_left lip (by positivity))
  refine (clip.trans (add_le_add_left b _)).trans_eq ?_
  rw [neg_add,exp_add,exp_neg]
  field_simp

theorem Cover.scalar {N b y E L : ℝ} (A : Cover I J N) (o : I) (hb : 0 ≤ b)
    {d : ℕ → ℝ} {a : ℕ → I → ℝ}
    (k : 0 < K) (p : 0 ≤ C) (h : Updates (A.cell o hb) C K d a)
    (clip : y ≤ d 0 + E / exp (b*N/4))
    (lip : cost (A.cell o hb) (a 0) ≤ L*exp (b*N/4)) :
    y ≤ (4*C*L+E)*exp (-(b*N/4)) := by
  let x := b*N/4
  have e : exp (-(b*N/2)) = exp (-(x+x)) := by
    dsimp [x]
    ring_nf
  generalize (A.cell o hb) = Q at h lip
  revert Q
  rw [e]
  exact fun Q h lip => clipped Q k p h clip lip

end YMCS.Conditioning
end
