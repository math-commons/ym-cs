import DepthAllWard

/-! Compare with a smoothed representative at each finite step and
then take the limit. No convergence of gauge potentials is needed. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation
open YMCS.Stationary YMCS.Stationary.Reduced Assembly.Moving
open YMCS.Variation.Depth

def smoothInput (S : EdgeRows l M) (v : Vars M) : Vars (fine l M) :=
  fun i => pairing (S i.1 i.2) v

lemma smooth_change (ht : 0 < τ) (s : Transition l τ M)
    {P : Potential l M} {S : EdgeRows l M} (q : Representative s.B P S r (Z/l.val)) (v : Vars M) :
    smoothInput S v - s.linear v = Infinitesimal.gradient (gauge P v) := by
  unfold Transition.linear Transition.path
  rw [tangent_eq s.B (Inputs.solved s.old.live) ht v]
  funext i
  change pairing (S i.1 i.2) v - fill (response s.B (assemble M v)) i.1 i.2 =
    pairing (P i.1.1 i.2) v - pairing (P (Torus.step i.1.1 i.1.2) i.2) v
  rw [q.identity]
  ring

lemma smooth_price (hr : 0 < r) (hz : 0 ≤ Z) (s : Transition l τ M)
    {P : Potential l M} {S : EdgeRows l M} (q : Representative s.B P S r (Z/l.val)) (v : Vars M) :
    ‖smoothInput S v‖ ≤ (Z/l.val)*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (q.row i.1 i.2) (norm_nonneg _))
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hr.le dist_nonneg))) (norm_le_pi_norm v j) (norm_nonneg _)
    (by positivity)

lemma smooth_growth (hr : 0 < r) (hz : 0 ≤ Z) (s : Transition l τ M)
    {P : Potential l M} {S : EdgeRows l M} (q : Representative s.B P S r (Z/l.val))
    (T : FormAt (fine l M) p) (v : Fin p → Vars M) :
    ‖T (smoothInput S ∘ v)‖ ≤ ‖T‖ * (Z/l.val)^p * ∏ i, ‖v i‖ := by
  refine (T.le_opNorm _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => smooth_price hr hz s q (v i))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

variable {x y : ℕ → Transition l τ M}
  {T T' : FormAt M p} {U U' : FormAt (fine l M) p}

lemma limit_growth (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (hz : 0 ≤ Z)
    (m : Smooth l τ r (Z/l.val)) (hp : 2 ≤ p) (g : Prior l τ p)
    (u : Reaches (fun i => (x i).old) U) (w : Cluster l τ U') (v : Fin p → Vars M) :
    ‖(U-U') (linearLimit l τ ∘ v)‖ ≤ ‖U-U'‖ * (Z/l.val)^p * ∏ i, ‖v i‖ := by
  have c : Tendsto (fun i => (x i).linear ∘ v) atTop (𝓝 (linearLimit l τ ∘ v)) :=
    tendsto_pi_nhds.mpr fun j => linear_limit (x := x) hl ht u.1 (v j)
  apply le_of_tendsto (((U-U').cont.tendsto _).comp c).norm
  refine Eventually.of_forall fun i => ?_
  obtain ⟨P,S,q⟩ := m (x i).old.live (x i).B
  have z := change_all hp g (show Cluster l τ U from ⟨_,u⟩) w (smoothInput S ∘ v)
    ((x i).linear ∘ v) (fun j => ⟨_,smooth_change ht (x i) q (v j)⟩)
  exact (congrArg norm z.symm).trans_le (smooth_growth hr hz (x i) q _ v)

theorem higher_contract (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (hz : 0 ≤ Z)
    (m : Smooth l τ r (Z/l.val)) (hp : 3 ≤ p) (g : Prior l τ p)
    (a : Reaches (fun i => (x i).next) T) (b : Reaches (fun i => (y i).next) T')
    (u : Reaches (fun i => (x i).old) U) (w : Reaches (fun i => (y i).old) U') :
    ‖T-T'‖ ≤ (l.val:ℝ) * (‖U-U'‖ * (Z/l.val)^p) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [transfer_limit (x := x) (y := y) hl ht hp g a b u w v,norm_mul,Real.norm_of_nonneg
    (by positivity : (0:ℝ) ≤ l.val),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (limit_growth (x := x) hl ht hr hz m (by omega) g u ⟨_,w⟩ v) (by positivity)

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
