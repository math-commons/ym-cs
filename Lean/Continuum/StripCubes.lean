import StripFour
/-! A single sequence of cubes for each fixed word combination. The strip width h is fixed, and each separation may have a different threshold. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

structure Rates (F : Box) (d : ℕ) (z μ : ℝ) : Prop where
  live : 0 < d
  speed : 0 < μ
  uniform : Uniform F z (log d)
  fast : Fast F z d (pref d) μ

lemma get_rates (a : Result F r) : ∃ (d : ℕ) (z μ : ℝ), d ≤ r ∧ Rates F d z μ := by
  obtain ⟨z,d,μ,p,q,m,u,l,_⟩ := a
  exact ⟨d,z,μ,q,p,m,u,l⟩

def states (S : Spectrum F) (L : ℕ → ℝ) (n : ℕ) := S.L (L n) (L n)

def corr (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ)
    (n : ℕ) (s : ℝ) := ∑' i, pairTerms (P n) (states S L n) μ h (L n) s i

def rejected (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ)
    (d n : ℕ) (s : ℝ) := discarded (P n) (states S L n) μ h (L n) d s

def Series (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) :=
  ∀ s : ℝ, 0 ≤ s → ∀ᶠ n in atTop, Summable (pairTerms (P n) (states S L n) μ h (L n) s)

def Plane (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) (g : ℝ → ℝ) :=
  ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => corr S L P μ h n s) atTop (𝓝 (g s))

def Drops (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) (d : ℕ) :=
  ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => rejected S L P μ h d n s) atTop (𝓝 0)

def Fourth (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) :=
  ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, ∀ᶠ n in atTop, ∃ v B : ℝ,
    0 < v ∧ 2*(2*h+s)+v < L n ∧
    HasSum (fourthTerms (P n) (states S L n) μ h (L n) s v) B ∧ B ≤ C

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

theorem Fourth.drops (a : Fourth S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (u : Series S L P μ h) : Drops S L P μ h d := by
  intro s p
  obtain ⟨C,q⟩ := a s p
  have t := ((prob_cubes r.fast r.live r.uniform S r.speed).comp l).mul_const C
  rw [zero_mul] at t
  have v : Tendsto (fun n => (rejected S L P μ h d n s)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [l.eventually (eventually_gt_atTop 0),q,u s p] with n b f k
    obtain ⟨v,B,_,_,w,g⟩ := f
    have i := S.heat _ _ b b
    exact (four_strip i b k w d).trans (mul_le_mul_of_nonneg_left g (prob_tail_nn i b d))
  have y := v.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at y
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using y

theorem assembly (a : Rates F d z μ) (l : Tendsto L atTop atTop)
    (u : Series S L P μ h) (v : Drops S L P μ h d) (w : Plane S L P μ h g) :
    Transfer (fun n => entry (P n) (states S L n) μ h (L n))
      (fun n => shifted (states S L n) μ) d (fun n => width (pref d) μ (L n))
      (μ/2) (corr S L P μ h) (rejected S L P μ h d) g := by
  refine ⟨l.eventually (shift_cubes a.fast a.live a.uniform S a.speed),
    (shrink (pref d) a.speed).comp l,?_,?_,?_,v,w⟩
  · filter_upwards [l.eventually (eventually_gt_atTop 0)] with n p
    exact amp_nn (prob_nn (S.heat _ _ p p) p)
  · intro s p
    exact (u s p).mono fun _ i => i.hasSum
  intro s p
  filter_upwards [l.eventually (eventually_gt_atTop 0),u s p] with n b q
  exact discarded_sum (S.heat _ _ b b) b q d

end Strip

end Exterior
end YMCS.Five
end
