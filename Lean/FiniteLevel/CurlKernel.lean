import CurlGram
/-!
# Transverse link covariance and freedom in the longitudinal part
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

abbrev Rows := ℕ → ℕ → ℕ → ℕ → Row
def symbol (v w : Rows) (N i j k : ℕ) : ℂ :=
    gram (v N i j k) (w N i j k) / denom N i j k

def longitudinal (v w : Rows) (N i j k : ℕ) (a b : Row) :=
    symbol v w N i j k + dot (v N i j k) (gradient N i j k) * conj (dot (w N i j k) a) +
      dot (v N i j k) b * conj (dot (w N i j k) (gradient N i j k))

def transverse (v : Rows) := ∀ N i j k, dot (v N i j k) (gradient N i j k) = 0

lemma invariant {v w : Rows} (h : transverse v) (g : transverse w) (N i j k : ℕ) (a b : Row) :
    longitudinal v w N i j k a b = symbol v w N i j k := by
  simp [longitudinal,h N i j k,g N i j k]

lemma symbol_xx (N i j k : ℕ) : symbol rowX rowX N i j k = (diag N i j k:ℂ) := by
  rw [symbol,gram_xx,diag,denom]
  push_cast
  ring

lemma symbol_yy (N i j k : ℕ) : symbol rowY rowY N i j k = symbol rowX rowX N j i k := by
  rw [symbol,symbol,gram_yy,denom,denom,add_comm (omega N i)]

lemma symbol_xy (N i j k : ℕ) : symbol rowX rowY N i j k =
    centered N j * centered N i * filterAt N k / denom N i j k := by
  rw [symbol,gram_xy,centered_conj,mul_neg,neg_mul,neg_neg]

lemma symbol_yx (N i j k : ℕ) : symbol rowY rowX N i j k = symbol rowX rowY N i j k := by
  have e : symbol rowY rowX N i j k = conj (symbol rowX rowY N i j k) := by
    rw [symbol,symbol,gram_swap,map_div₀,Complex.conj_ofReal]
  rw [e,symbol_xy]
  simp only [map_div₀,map_mul,centered_conj,neg_mul_neg,Complex.conj_ofReal]

lemma xy_odd (p : 0 < N) (q : j ≤ N) (i k : ℕ) :
    symbol rowX rowY N i (N-j) k = -symbol rowX rowY N i j k := by
  rw [symbol_xy,symbol_xy,centered_reverse p q,denom,denom,omega_reverse p q,
    neg_mul,neg_mul,neg_div]

#print axioms invariant
#print axioms symbol_xx
#print axioms symbol_yy
#print axioms symbol_xy
#print axioms symbol_yx
#print axioms xy_odd

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
