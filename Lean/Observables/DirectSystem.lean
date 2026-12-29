import DirectLevels

/-!
# A triangular linear test on one stationary step
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}


def diagonal (l : ℕ+) (o : Sensor P) (r : Coefficients M) (j : Fin r.count) :=
  if o.factor l = (r.index j).factor l then ‖r.weight j‖ else 0

def Rising (l : ℕ+) (o : Sensor P) (s : Sensor M) :=
  o.factor l = s.factor l ∨ o.factor l * Real.sqrt l.val ≤ s.factor l

structure TransferRow (p : Setup l τ k) (B : Moves l N) (i : ℕ)
    (o : Sensor (subGrid l N (i+1))) (H : ℝ) (r : Coefficients (subGrid l N i)) : Prop where
  bound : r.size p (priorSite l N i o.base) ≤ H
  higher : ∀ j, Rising l o (r.index j)
  mass : ∑ j, diagonal l o r j ≤ 1
  closed : o.closed → r.closed
  acts : ∀ a, r.symbol p (Ward.Scalar.basis a) =
    o.factor l • o.linear p (derivatives p B i a)

def Controlled (p : Setup l τ k) (V : Views l N) (i : ℕ) (C : ℝ) :=
  ∀ s : Sensor (subGrid l N i), PaysAt p i s.base (s.read p ∘ view p (V i))
    (C / s.factor l ^ i)

def bill (p : Setup l τ k) (i : ℕ) (y : Site M) (r : Coefficients M)
    (C : ℝ) (j : Fin r.count) :=
  ‖r.weight j‖ * (rateMove p i (dist (locate y) (locate (r.index j).base)) *
    (C / (r.index j).factor l ^ i))

lemma Controlled.pay (h : Controlled p V i C) (y : Site (subGrid l N i))
    (r : Coefficients (subGrid l N i)) :
    PaysAt p i y (r.read p ∘ view p (V i)) (∑ j, bill p i y r C j) :=
  sum_paid (f:=fun j U => r.weight j * (r.index j).read p (view p (V i) U))
    (fun j => ((h (r.index j)).move y).mul _)

lemma price_shift {a b c t r e w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (u : r ≤ 1 + t*e) (v : r ≤ e) (d : ℝ) (p : 0 ≤ d)
    (g : (a = b ∧ d = w) ∨ a ≤ t*b) :
    a * (w * (r * (c/b))) ≤ (d + t*(w*e))*c := by
  rcases g with ⟨h,h'⟩|h
  · rw [h',← h]
    calc
      _ = w*r*c := by field_simp
      _ ≤ w*(1+t*e)*c := by gcongr
      _ = _ := by ring
  calc
    _ ≤ t*b * (w * (e * (c/b))) := by gcongr
    _ = t*(w*e)*c := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left p

variable {r : Coefficients (subGrid l N i)}

lemma TransferRow.charge (v : TransferRow p B i o H r) (c : 0 ≤ C) :
    o.factor l ^ i * (∑ j, bill p i (priorSite l N i o.base) r C j) ≤
      (1 + stepSize l i * H)*C := by
  let y := priorSite l N i o.base
  let a (j : Fin r.count) :=
    ‖r.weight j‖ * Real.exp (p.s₂.r * dist (locate y) (locate (r.index j).base))
  have z (j : Fin r.count) : o.factor l ^ i * bill p i y r C j ≤
      (diagonal l o r j + stepSize l i * a j)*C := by
    refine price_shift (pow_pos (o.positive l) i) (pow_pos ((r.index j).positive l) i)
      c (norm_nonneg _) (step_pos l i).le (rate_pos ..).le (rate_split p i _)
      (rate_full p i dist_nonneg) _ ?_ ?_
    · unfold diagonal
      split <;> positivity
    rcases v.higher j with h|h
    · exact Or.inl ⟨congrArg (· ^ i) h,if_pos h⟩
    right
    rw [step_formula,← div_eq_inv_mul,le_div_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (o.positive l).le (Real.sqrt_nonneg _)) h _
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => z j)).trans ?_
  rw [← sum_mul,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_right (add_le_add v.mass
    (mul_le_mul_of_nonneg_left v.bound (step_pos l i).le)) c

#print axioms Controlled.pay
#print axioms price_shift
#print axioms TransferRow.charge

end YMCS.Marked.XJ.Match.Compatible.LocalLift
