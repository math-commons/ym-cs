import TorusStressCompactGap
/-! A finite-index band need not coincide with the exact ground eigenspace. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

def After (X : ℕ → ℝ) (d : ℕ) (μ : ℝ) : Prop :=
  ∀ j, d ≤ j → 0 < X j → μ ≤ jump X j

def bandScale (d : ℕ) (t : ℝ) :=
  -log (((d:ℝ) + 1/2)/(d+1)) / t

lemma bandScale_pos (d : ℕ) (p : 0 < t) : 0 < bandScale d t := by
  have q : ((d:ℝ) + 1/2)/(d+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact div_pos (neg_pos.mpr (log_neg (by positivity) q)) p

lemma counted_mass (h : HeatList f X) (p : 0 < t) (b : d ≤ j) :
    ((d:ℝ)+1) * unitWeight X j ^ t ≤ effective f t := by
  have a := heat_mass_sum h p
  have m (i : ℕ) (e : i ∈ range (d+1)) : unitWeight X j ^ t ≤ unitWeight X i ^ t :=
    rpow_le_rpow (unit_bounds h j).1
      (div_le_div_of_nonneg_right (h.2.1 ((Nat.le_of_lt_succ (mem_range.mp e)).trans b))
        h.top.le) p.le
  have u := (sum_le_sum m).trans (a.summable.sum_le_tsum _ (fun i _ =>
    rpow_nonneg (unit_bounds h i).1 _))
  rw [a.tsum_eq,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at u
  exact u.trans (effective_ge h p)

theorem band_price (h : HeatList f X) (p : 0 < t)
    (b : effective f t ≤ (d:ℝ) + 1/2) : After X d (bandScale d t) := by
  intro j a e
  have v := (counted_mass h p a).trans b
  rw [unit_exp h e] at v
  have r := log_le_log (exp_pos _) ((le_div_iff₀' (by positivity : 0 < (d:ℝ)+1)).mpr v)
  rw [log_exp] at r
  rw [bandScale,div_le_iff₀ p]
  linarith

lemma After.ceiling (h : HeatList f X) (a : 0 < μ) (v : After X d μ) :
    multiplicity X ≤ d := by
  by_contra! b
  have e := (counted h).2.2 d b
  have q := v d le_rfl (by rw [e]; exact h.top)
  simp only [jump,Torus.ShortTrace.energy,e,sub_self] at q
  exact a.not_ge q

end YMCS.Marked.Stress
end
