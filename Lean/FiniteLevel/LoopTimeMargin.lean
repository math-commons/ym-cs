import LoopTimeWindows
/-!
# A fixed universal coefficient for every normalized Wilson history
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer CommonTime
variable [CompleteSpace E]

lemma Transfer.curvature_le (F : CommonTime.Flow E) (x : E) {ρ : ℝ} (p : 0 ≤ ρ)
    (h : Below (distribution F x) ρ) (n : ℕ) :
    CommonTime.energy F x n ≤ ‖x‖^2 * ρ^n := by
  have b : Integrable (fun z : Band => z.val^n * (1-z.val)^2) (distribution F x) :=
    integrable_band (by fun_prop)
  rw [← curvature,← mass,← smul_eq_mul,← integral_const]
  refine integral_mono_ae b (integrable_const _) ?_
  filter_upwards [h] with z a
  rcases a with k|k
  · exact (mul_le_of_le_one_right (pow_nonneg z.property.1 _)
      (pow_le_one₀ (sub_nonneg.mpr z.property.2) (sub_le_self _ z.property.1))).trans
        (pow_le_pow_left₀ z.property.1 k _)
  simp [k,pow_nonneg p]

namespace Model
variable (A : Model S E) {μ : ℝ}

lemma unit_probe (v : TestWord) : ‖A.probe v‖^2 ≤ 1 := by
  have h := (Complex.re_le_norm _).trans
    (A.law.bound (reverse (witness v).word ++ (witness v).word))
  rw [probe,← inner_self_eq_norm_sq (𝕜:=ℂ),A.basis.inner]
  exact h

theorem sharp_bend (p : 0 < μ) (h : Gap (reduced A.flow) μ) (v : TestWord) (n : ℕ) :
    bendAt S v n ≤ Real.exp (-μ)^n := by
  rw [← A.energy_channel]
  exact (Transfer.curvature_le _ _ (Real.exp_pos _).le
    ((A.gap_iff_measures p).mp h v) n).trans
    (mul_le_of_le_one_left (by positivity) (A.unit_probe v))

variable {I : Type} {G : Grid I} {f : Filter I} {l : ℕ} {z : I → ℤ}

theorem late_gap [f.NeBot] (a : G.HasLimit f l S) (u : G.At f z 1) (p : 0 < μ) :
    Gap (reduced A.flow) μ ↔ G.Late f l z μ := by
  rw [A.gap_iff_sparse p,a.late u]

theorem seen_active [f.NeBot] (a : G.HasLimit f l S) (u : G.At f z 1) :
    Active (reduced A.flow) ↔ G.Seen f l z := by
  rw [A.signal_iff,a.signal u]

end Model

#print axioms Transfer.curvature_le
#print axioms Model.unit_probe
#print axioms Model.sharp_bend
#print axioms Model.late_gap
#print axioms Model.seen_active

end YMCS.Torus.WilsonLoop.Time
