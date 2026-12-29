import WilsonMomentStrip
/-!
# Recovering the compact measure and the whole real profile from interior samples
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}


def recover (x : ℝ) : Band := ⟨Real.exp (-|x|),
  (Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩

lemma recover_meas : Measurable recover :=
  (measurable_id.abs.neg.exp).subtype_mk

lemma recover_half (p : Spectral G μ) (r : |ε| = 1) :
    (half μ ε).map recover = (μ:Measure Band) := by
  rw [half,Measure.map_map recover_meas (meas_energy _)]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [p.positive] with x h
  apply Subtype.ext
  change Real.exp (-|ε*Real.log x.val|) = x.val
  rw [abs_mul,r,one_mul,abs_of_nonpos (Real.log_nonpos h.le x.2.2),neg_neg,Real.exp_log h]

lemma recover_bilateral (p : Spectral G μ) :
    (bilateral μ).map recover = (μ:Measure Band) + (μ:Measure Band) := by
  rw [bilateral,Measure.map_add _ _ recover_meas,recover_half p (by norm_num),
    recover_half p (by norm_num)]

theorem samples_unique (p : Spectral G μ) (q : Spectral H ν)
    (v : t ∈ interval) (e : Samples G H t) : μ = ν ∧ Set.EqOn G H (Set.Ioo (0:ℝ) 1) := by
  have r := recover_bilateral p
  rw [bilateral_unique p q v e,recover_bilateral q] at r
  have z : μ = ν := by
    apply Subtype.ext
    apply Measure.ext
    intro s _
    change (μ:Measure Band) s = (ν:Measure Band) s
    have h := congrArg (fun m : Measure Band => (m s).toReal) r
    simp only [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by linarith)
  refine ⟨z,?_⟩
  intro s h
  subst ν
  linarith only [p.read s h,q.read s h]

theorem spectral_unique (p : Spectral G μ) (q : Spectral G ν) : μ = ν :=
  (samples_unique p q (t:=0) (by norm_num [interval]) (.of_forall (fun _ => rfl))).1

#print axioms recover_half
#print axioms recover_bilateral
#print axioms samples_unique
#print axioms spectral_unique
end YMCS.Torus.WilsonLoop.Profile.Quadrature
