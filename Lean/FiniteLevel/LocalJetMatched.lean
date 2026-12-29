import LocalJetRescale
/-!
# Matched coefficients through each finite order give the full fixed-order tail
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)
variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Countable α] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
  {B : Finset ι} {x : ι} (hx : x ∈ B)

variable {a K : ℝ} (p : 0 < a) (u : a < (half P s).u) (d : a ≤ (half P s).δ)

def reflected (B : Finset ι) (x : ι) (q : Shift E) :=
  coeff (changed (boost V) q) (fresh (half P s) a p u.le d) μ B x

def Matched (B : Finset ι) (x : ι) (K : ℝ) (n : ℕ) : Prop :=
  ∃ q : Shift E, q.scale ≤ K * n ∧ ∀ m, highOrder V m = n →
    ‖inflated V P s μ B x m‖ =
      (q.scale^3 * P.t / a)^n * ‖reflected V P s μ p u d B x q m‖

include dim row hx

theorem shifted_bound (q : Shift E) :
    Summable (fun m => ‖reflected V P s μ p u d B x q m‖) ∧
      (∑' m, ‖reflected V P s μ p u d B x q m‖) ≤ 1 := by
  have r := changed_row (boost V) (half P s) q (row_boost V P s row) p u.le d
  obtain ⟨e,f,_⟩ := coefficients _ _ μ dim r u hx
  exact ⟨e,f.trans (pow_le_one₀ (div_nonneg p.le (p.trans u).le)
    ((div_le_one (p.trans u)).mpr u.le))⟩

theorem fixed_degree {n : ℕ} (g : Matched V P s μ p u d B x K n) :
    layer (highOrder V) (inflated V P s μ B x) n ≤
    (K^3/a * P.t * (n:ℝ)^3)^n := by
  obtain ⟨q,h,j⟩ := g
  obtain ⟨e,f⟩ := shifted_bound V P s μ dim row hx p u d q
  have b := (Summable.tsum_subtype_le (fun m => ‖reflected V P s μ p u d B x q m‖)
    {m | highOrder V m = n} (fun _ => norm_nonneg _) e).trans f
  have y := q.positive
  have w := P.tp
  unfold layer
  rw [tsum_congr (fun m : {m // highOrder V m = n} => j m.val m.property),tsum_mul_left]
  refine (mul_le_of_le_one_right (by positivity) b).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [show K^3 / a * P.t * (n:ℝ)^3 = (K*n)^3 * P.t/a by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ y.le h _) w.le) p.le

theorem full_tail (k : 0 ≤ K) (D : ℕ)
    (g : ∀ n, D ≤ n → Matched V P s μ p u d B x K n) :
    (∑' m, if D ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) ≤
      reserve (K^3/a) 3 D * P.t^D :=
  local_tail V P s μ dim row hx (by positivity) D 3
    (fun n r => fixed_degree V P s μ dim row hx p u d (g n r))

#print axioms shifted_bound
#print axioms fixed_degree
#print axioms full_tail

end YMCS.Curvature.Jet
