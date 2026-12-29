import CurlRealFactor

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

def straight (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :=
  (Cells.wave p).R l.val (Prediction.d (fine l M) i)

lemma multiply_k :
    Schur.k (foldMode l M p) i = straight l M p i * l.val * Schur.k p i := by
  have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  rw [Schur.k,Schur.k,diffSymbol,diffSymbol,folded,straight,TreeQuotient.Wave.R,div_mul_cancel₀ _ nz,
    Fin.sum_univ_eq_sum_range]
  exact (geom_sum_mul (p (Prediction.d (fine l M) i)) _).symm

lemma blind (e : straight l M p i = 0) : Cells.symbol l M p j = 0 := by
  have w : (Cells.wave p).A l.val (Prediction.d (fine l M)) = 0 := by
    unfold TreeQuotient.Wave.A
    rw [prod_eq_zero (mem_univ i) (by rw [show (Cells.wave p).R l.val
        (Prediction.d (fine l M) i) = 0 from e,zero_mul]),zero_pow (by decide)]
  rw [Cells.symbol,Cells.factor,w,mul_zero,zero_div]

/-- The coarse difference factors out of the response of one alias.
The quotient agrees with the cancelled polynomial even at a blind digit. -/
def crossed (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i j : Axis) :=
  conj (Cells.symbol l M p j) / (straight l M p i * l.val)

lemma crossed_k : Schur.k (foldMode l M p) i * crossed l M p i j =
    Schur.k p i * conj (Cells.symbol l M p j) := by
  rw [multiply_k,crossed]
  by_cases e : straight l M p i = 0
  · rw [blind i j p e]
    simp
  have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  field_simp

lemma quotient_curl (C₁ : Schur.Cov M) (h : Schur.Positive C₁) :
    Schur.k q i * ((C₁ q j:ℂ) * mat C₁ q j a) -
    Schur.k q j * ((C₁ q i:ℂ) * mat C₁ q i a) =
    wedge (Schur.k q) (Schur.Window.unit a) i j := by
  by_cases e : q = 0
  · simp [e,Schur.zero_k,wedge]
  have u (b : Axis) := Schur.current_eq h (fun _ => Schur.Window.unit a) e b
  have v (b : Axis) : Schur.current C₁ (fun _ => Schur.Window.unit a) q b = mat C₁ q b a := by
    rw [current_apply h]
    simp [Schur.Window.unit]
  simp only [v] at u
  rw [u,u,wedge]
  ring

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
