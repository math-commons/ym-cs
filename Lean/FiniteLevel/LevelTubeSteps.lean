import LevelTubeMotion
/-!
# A finite backward travel time chosen before the high radius
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

def rad (h : ℝ) (n : ℕ) := (3/4:ℝ)^n * h

lemma rad_pos (hh : 0 < h) (n : ℕ) : 0 < rad h n := by
  unfold rad
  positivity

lemma rad_anti (hh : 0 < h) : Antitone (rad h) := by
  intro i j e
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) e) hh.le

lemma rad_le (hh : 0 < h) (n : ℕ) : rad h n ≤ h := by
  simpa [rad] using rad_anti hh (Nat.zero_le n)

def Reaches (h s : ℝ) (d : ℕ) : Prop :=
  ∀ M : Shape, tube M (rad h d) ⊆ Noise.region M s

theorem travel (h : ℝ) (hs : 0 < s) : ∃ d, 0 < d ∧ Reaches h s d := by
  obtain ⟨b,k,f⟩ := inside (by positivity : 0 < Real.sqrt (2*s)/4)
  have g : Tendsto (rad h) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (3/4:ℝ)^n*h) atTop (𝓝 0)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).mul_const h
  obtain ⟨d,j,x⟩ := ((eventually_gt_atTop 0).and (g.eventually (gt_mem_nhds k))).exists
  refine ⟨d,j,?_⟩
  rintro M V ⟨u,v,r,e⟩
  have i := small_faces u (e ▸ f (r.trans x.le))
  have eq : (4 * (Real.sqrt (2*s)/4))^2/2 = s := by
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.sq_sqrt (by positivity)]
    ring
  rwa [eq] at i

def Shrinks (h u : ℝ) (d : ℕ) : Prop :=
  ∀ {l : ℕ+} {M : Shape} {n : ℕ}, n < d → ∀ {U : Field (fine l M)},
    Contract l M (rad h n) U → ∀ {Y : Space2 l M}, Box u Y →
      displace l M U Y.ofLp ∈ tube (fine l M) (rad h (n+1))

theorem shrinking (g : Stable q) (a : Inside h q) (hh : 0 < h) (d : ℕ) :
    ∃ u, 0 < u ∧ Shrinks h u d := by
  obtain ⟨u,p,f⟩ := motion g a (div_pos (rad_pos hh d) (by norm_num : (0:ℝ) < 4))
  refine ⟨u,p,?_⟩
  intro l M n le U i Y y
  apply tube_mono _ (f (rad_le hh n) i y)
  have e : rad h (n+1) = 3/4 * rad h n := by unfold rad; ring
  rw [e]
  linarith [rad_anti hh le.le]

#print axioms travel
#print axioms shrinking

end YMCS.Level.PureGuard
