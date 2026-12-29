import TorusLimit
import ComplexReturn

/-! Two actual finite partition functions, a common physical subtraction,
and the order of limits in the unmarked return. The scalars may vary
without bound. All comparison estimates are hypotheses. -/

noncomputable section
namespace YMCS.Torus
open Filter Real
open scoped Topology

namespace Pressure

lemma log_error {z : ℂ} {d : ℝ} (hz : ‖1-z‖ ≤ d) (hd : d ≤ 1/2) :
    |Real.log ‖z‖| ≤ 2*d := by
  have h := (norm_sub_norm_le 1 z).trans hz
  rw [norm_one] at h
  rw [norm_sub_rev] at hz
  have h' := (norm_sub_norm_le z 1).trans hz
  rw [norm_one] at h'
  have hp : 0 < ‖z‖ := by linarith
  have h0 : 0 ≤ d := (norm_nonneg _).trans hz
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at l
  have e : ‖z‖⁻¹ ≤ 1+2*d := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ ‖z‖ by linarith) h0]
  rw [abs_le]
  constructor <;> linarith [Real.log_le_sub_one_of_pos hp]

variable {I : Type*} {F : Filter I}

/-- s is the restored scalar divided by the full positive trace. z is the
reduced cap integral. The constants for a positive stopping count are local. -/
structure Stop (F : Filter I) (δ : ℝ) where
  s : I → ℂ
  z : I → ℂ
  y : ℂ
  T : ℝ
  A : ℝ
  positive : 0 < T
  fixed : Tendsto z F (𝓝 y)
  cap : ∀ᶠ i in F, ‖1-s i*z i‖ ≤ δ ∧ ‖s i‖*T ≤ A

theorem nonzero [F.NeBot] {d : ℝ} (S : Stop F d) (hd : d ≤ 1/2) : S.y ≠ 0 :=
  ComplexReturn.reduced_nonzero S.fixed S.positive (by linarith) S.cap

theorem restore {d : ℝ} (S : Stop F d) (hd : d ≤ 1/2) :
    ∀ᶠ i in F, |Real.log ‖S.s i‖ + Real.log ‖S.z i‖| ≤ 2*d := by
  filter_upwards [S.cap] with i hi
  have e := hi.1
  have h := (norm_sub_norm_le 1 (S.s i*S.z i)).trans e
  rw [norm_one,norm_mul] at h
  have hp : 0 < ‖S.s i‖ * ‖S.z i‖ := by linarith
  have g := log_error e hd
  rw [norm_mul, Real.log_mul] at g
  · exact g
  · exact left_ne_zero_of_mul hp.ne'
  · exact right_ne_zero_of_mul hp.ne'

/-- At each stop compare the removed scalars per physical volume on the
same cutoff. L is the logarithm of the original trace, C the reference
logarithm, r the ratio of the volumes. -/
structure Pair (F : Filter I) (L C r : I → ℝ) (d : ℝ) where
  target : Stop F d
  ref : Stop F d
  cover : ∀ᶠ i in F, |(L i + Real.log ‖target.s i‖) -
    r i * (C i + Real.log ‖ref.s i‖)| ≤ d

variable {L C r : I → ℝ}

def read {d : ℝ} (P : Pair F L C r d) (i : I) :=
  Real.log ‖P.target.z i‖ - r i * Real.log ‖P.ref.z i‖

theorem reduced [F.NeBot] {d v : ℝ} (P : Pair F L C r d)
    (hd : d ≤ 1/2) (hv : Tendsto r F (𝓝 v)) :
    Tendsto (read P) F (𝓝 (Real.log ‖P.target.y‖ - v * Real.log ‖P.ref.y‖)) :=
  (P.target.fixed.norm.log (norm_ne_zero_iff.mpr (nonzero _ hd))).sub
    (hv.mul (P.ref.fixed.norm.log (norm_ne_zero_iff.mpr (nonzero _ hd))))

theorem compare {d B : ℝ} (P : Pair F L C r d) (hd : d ≤ 1/2)
    (hr : ∀ᶠ i in F, |r i| ≤ B) :
    ∀ᶠ i in F, dist (L i - r i * C i) (read P i) ≤ (3+2*B)*d := by
  filter_upwards [restore P.target hd,restore P.ref hd,P.cover,hr] with i h₁ h₂ h₃ h₄
  have f := mul_le_mul h₄ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₄)
  rw [← abs_mul,abs_le] at f
  rw [abs_le] at h₁ h₃
  rw [Real.dist_eq, read, abs_le]
  constructor <;> linarith

/-- Reindexing the observation counts above any fixed threshold gives this
form. No shared rate for the convergence at different counts is required. -/
def Calibrated (F : Filter I) (L C r : I → ℝ) : Prop :=
  (∃ v, Tendsto r F (𝓝 v)) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ h, Nonempty (Pair F L C r (δ h))

theorem convergence [F.NeBot] (h : Calibrated F L C r) :
    ∃ p, Tendsto (fun i => L i - r i * C i) F (𝓝 p) := by
  classical
  obtain ⟨⟨v,hv⟩,δ,hδ,hp⟩ := h
  let P := fun j => Classical.choice (hp j)
  have hr : ∀ᶠ i in F, |r i| ≤ |v|+1 :=
    (hv.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hi => le_of_lt hi
  have hd : ∀ᶠ j in atTop, δ j ≤ 1/2 :=
    (hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ hj => le_of_lt hj
  have a := FixedGrid.from_reduced
    (v := fun j => read (P j))
    (hd.mono (fun j hj => compare (P j) hj hr))
    (hd.mono (fun j hj => reduced (P j) hj hv))
  have s : Tendsto (fun j => (3+2*(|v|+1))*δ j + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa using (hδ.const_mul (3+2*(|v|+1))).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p,_,t⟩ := FixedGrid.fixed_grid_limit s a
  exact ⟨p,t⟩

end Pressure

variable {R g₂ : ℝ} {k : ℤ}

def physicalLog (g₂ : ℝ) (k : ℤ) (r : Mesh R) :=
  Real.log (Z r.sides (beta g₂ r.a) k).re
def referenceLog (g₂ : ℝ) (k : ℤ) (r : Mesh R) :=
  Real.log (Z (cube r.ref) (beta g₂ r.a) k).re
def volumeRatio (r : Mesh R) := (∏ i, lengths r i) / (r.a * r.ref.val)^3

theorem subtract_log (h : PositiveTrace k) (hg : 0 < g₂) (r : Mesh R) :
    partition g₂ k r =
      ↑(Real.exp (physicalLog g₂ k r - volumeRatio r * referenceLog g₂ k r)) := by
  have hp := h r.sides r.counts _ (show 0 < beta g₂ r.a from
    div_pos (by norm_num) (mul_pos r.pos hg))
  rw [partition,physicalLog,volumeRatio,referenceLog]
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hp.2,Complex.ofReal_mul,mul_comm]
  conv_lhs => lhs; rw [hp.1]
  congr 3
  ring

theorem partition_convergence {I : Type*} {F : Filter I} [F.NeBot]
    (mesh : I → Mesh R) (h : PositiveTrace k) (hg : 0 < g₂)
    (cost : Pressure.Calibrated F (physicalLog g₂ k ∘ mesh)
       (referenceLog g₂ k ∘ mesh) (volumeRatio ∘ mesh)) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (partition g₂ k ∘ mesh) F (𝓝 (z:ℂ)) := by
  obtain ⟨p,hp⟩ := Pressure.convergence cost
  refine ⟨Real.exp p,Real.exp_pos _,?_⟩
  have hlim := (Complex.continuous_ofReal.continuousAt (x := Real.exp p)).tendsto.comp hp.rexp
  exact hlim.congr (fun i => (subtract_log h hg (mesh i)).symm)

/-- Qualitative limit from calibrated pressure and approximations to the
separated moments. Supplying the estimates for all mesh arguments still
requires the extension from the small compatible boxes. -/
theorem calibrated_limit (h : PositiveTrace k) (hg : 0 < g₂)
    (cost : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
       Pressure.Calibrated (approach (thermalNode (R := R)) L) (physicalLog g₂ k)
         (referenceLog g₂ k) volumeRatio)
    (fields : ∀ n (p : Fin n → Label), Reduced (fieldNode (R := R))
      (reading g₂ k p) (separated n)) :
    FixedTorusLimit g₂ k R := by
  classical
  refine ⟨h,?_,fun n p => returns_of_reduced _ _ _ (fields n p)⟩
  have each (L) : ∃ z : ℝ, L ∈ sizes → 0 < z ∧
      Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z:ℂ)) := by
    by_cases hL : L ∈ sizes
    · letI := (cost L hL).1
      obtain ⟨z,hz,lim⟩ := partition_convergence (F := approach (thermalNode (R := R)) L)
        (fun r => r) h hg (cost L hL).2
      exact ⟨z,fun _ => ⟨hz,lim⟩⟩
    exact ⟨1,fun hs => False.elim (hL hs)⟩
  choose z hz using each
  have joint : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
      Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z L : ℂ)) :=
    fun L hL => ⟨(cost L hL).1,(hz L hL).2⟩
  refine ⟨fun L => (z L:ℂ), ⟨continuous_returns _ _ _ _ joint,joint⟩,
    fun L hL => ⟨Complex.ofReal_im _,?_⟩⟩
  exact (hz L hL).1

end YMCS.Torus
end
