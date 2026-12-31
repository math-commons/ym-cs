import SlopeSign

/-!
# The oriented transverse entry of the integrated Wilson response
Momentum reversal exchanges the vertices. This calculation uses the
spinor adjugate and does not assume a Ward identity or a degree value.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace YMCS.Terminal.Band.SlopeSign

lemma adj_rep (a : ℝ) (x : Triple) :
    adjugate (rep a x) = rep a (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,adjugate_fin_two] <;> ring

lemma adj_prop (q : Triple) : prop (-q) = adjugate (prop q) := by
  have a : even (-q) = even q := by simp [even]
  have b : sine (-q) = -sine q := by ext; simp [sine]
  have c : mag (even q) (-sine q) = mag (even q) (sine q) := by simp [mag]
  rw [prop, a, b, prop, invSpin, invSpin, c, adjugate_smul, adj_rep]
  simp [YMCS.Torus.Spin]

lemma adj_vertex (q : Triple) (i : Fin 3) :
    vertex (-q) i = -adjugate (vertex q i) := by
  have a : cosine (-q) = cosine q := by ext; simp [cosine]
  have b : sine (-q) = -sine q := by ext; simp [sine]
  rw [vertex, a, b, vertex, velocity, velocity, adj_rep]
  generalize axisPart (cosine q) i = v
  ext m n
  fin_cases m <;> fin_cases n <;> simp [rep] <;> ring

lemma trace_adj (A : Spinor) : (adjugate A).trace = A.trace := by
  simp [adjugate_fin_two, trace, Fin.sum_univ_two, add_comm]

lemma point_eq (q : Triple) (i k j : Fin 3) :
    point q i k j = -2 * (prop q * vertex q i * prop q * vertex q k * prop q * vertex q j).trace := by
  rw [point, (bubble_d q i k j).deriv, coefficient]
  simp only [maurer, prop, vertex, Matrix.mul_assoc]

lemma reverse_point (q : Triple) (i k j : Fin 3) :
    point (-q) i k j = -point q j k i := by
  rw [point_eq, point_eq, adj_prop, adj_vertex, adj_vertex, adj_vertex]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← adjugate_mul_distrib, trace_neg, trace_adj]
  have f (a b c d : Spinor) :
      (d * (a * (c * (a * (b * a))))).trace = (a*d*a*c*a*b).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [f]
  ring

lemma cyclic_point (q : Triple) (i k j : Fin 3) :
    point q i k j = point q j i k := by
  rw [point, point, (bubble_d q i k j).deriv, (bubble_d q j i k).deriv]
  unfold coefficient
  dsimp only
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma change_sign (f : Triple → ℂ) :
    (∫ q, f (-q) ∂measureBox) = ∫ q, f q ∂measureBox := by
  have e : Neg.neg ⁻¹' box = box := by
    ext q
    simp only [Set.mem_preimage,box,Set.mem_Icc, Pi.le_def, Pi.neg_apply]
    constructor
    · exact fun h => ⟨fun i => by linarith [h.2 i], fun i => by linarith [h.1 i]⟩
    · exact fun h => ⟨fun i => by linarith [h.2 i], fun i => by linarith [h.1 i]⟩
  have a := (Measure.measurePreserving_neg (MeasureTheory.volume : Measure Triple)).setIntegral_preimage_emb
    measurableEmbedding_neg f box
  rw [e] at a
  exact a

theorem band_skew (i k j : Fin 3) :
    band measureBox i k j = -band measureBox j k i := by
  unfold band
  rw [← change_sign (fun q => point q i k j)]
  simp only [reverse_point, integral_neg]

theorem band_rotate (i k j : Fin 3) :
    band measureBox i k j = band measureBox j i k :=
  integral_congr_ae (Filter.Eventually.of_forall fun q => cyclic_point q i k j)

/-- In the order link 0, derivative 2, link 1 the sign is negative. -/
theorem axis_response : band measureBox 0 2 1 / factor = -(slope : ℂ) := by
  have eq : polar (band measureBox) = -band measureBox 0 2 1 := by
    unfold polar
    rw [band_rotate 1 2 0, band_rotate 2 0 1, band_rotate 1 2 0,
        band_rotate 1 0 2, band_rotate 2 1 0, band_skew 0 1 2, band_rotate 2 1 0]
    ring
  rw [← bubble_eq, eq, neg_div, neg_neg]

#print axioms axis_response

end YMCS.Terminal.Band.SlopeSign
end
