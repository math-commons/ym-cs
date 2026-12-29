import StripComparison
/-! The mass at separation zero is uniformly bounded in either route. No separate assumption of convergence at zero is needed. -/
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

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

theorem Control.inputs (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) : Series S L P μ h ∧ Drops S L P μ h d := by
  rcases c with a|⟨a,b⟩
  · exact ⟨a.series l S r.speed h,a.drops l S r h⟩
  exact ⟨a,b.drops l r a⟩

def Envelope (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, corr S L P μ h n 0 ≤ C

theorem Fourth.envelope (b : Fourth S L P μ h) (l : Tendsto L atTop atTop)
    (w : Series S L P μ h) : Envelope S L P μ h := by
  obtain ⟨C,q⟩ := b 0 le_rfl
  refine ⟨C+1,?_⟩
  filter_upwards [q,l.eventually (eventually_gt_atTop 0),w 0 le_rfl] with n f p i
  obtain ⟨v,B,_,_,u,c⟩ := f
  have a := S.heat _ _ p p
  have r := four_strip a p i u 0
  have e : probTail (S.L (L n) (L n)) 0 (L n) = 1 := (prob_one a p).tsum_eq
  have g : discarded (P n) (S.L (L n) (L n)) μ h (L n) 0 0 = corr S L P μ h n 0 := by
    have y := discarded_sum a p i 0
    have j : bad (entry (P n) (S.L (L n) (L n)) μ h (L n))
        (shifted (S.L (L n) (L n)) μ) 0 0 = pairTerms (P n) (S.L (L n) (L n)) μ h (L n) 0 := by
      funext x; simp [bad,pairTerms]
    rw [j] at y
    exact y.tsum_eq.symm
  rw [e,g,one_mul] at r
  nlinarith only [r,c,sq_nonneg (corr S L P μ h n 0 - 1/2)]

lemma mass_from_pin (S : Spectrum F) (hd : 0 < d) (p : 0 < t)
    (u : Pin S z d (t/2) t t ∧ Z F z (t/2) t t ≤ d+1) :
    mass (thermal (S.L t t) (t/2)) ≤ 3*((d:ℝ)+1) := by
  have a := thermal_list (S.heat _ _ p p) (half_pos p)
  have b := (three S z (half_pos p) p p).first.mul_left 3
  refine (hasSum_le ?_ a.sum.hasSum b).trans (mul_le_mul_of_nonneg_left u.2 (by norm_num))
  intro i
  rw [weight_thermal S z _ p p i]
  linarith only [mul_le_mul_of_nonneg_left ((u.1 0).mp hd) (a.nn i)]

theorem UniformColumns.envelope (b : UniformColumns P) (l : Tendsto L atTop atTop)
    (S : Spectrum F) (r : Rates F d z μ) (h : ℝ) : Envelope S L P μ h := by
  obtain ⟨C,q⟩ := b
  have v : Tendsto (fun n => L n/2) atTop atTop := l.atTop_div_const (by norm_num)
  refine ⟨3*((d:ℝ)+1)*C,?_⟩
  filter_upwards [q,l.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_ge_atTop (4*h)),
    v.eventually (r.uniform.pin r.live S (by norm_num : (1:ℝ) ≤ 2))] with n a p i k
  have j : L n ∈ Set.Icc (L n/2) (2*(L n/2)) := ⟨by linarith,by linarith⟩
  have y : L n/2 ∈ Set.Icc (L n/2) (2*(L n/2)) := ⟨le_rfl,by linarith⟩
  have g := mass_from_pin S r.live p (k _ y _ j _ j)
  have m := S.heat _ _ p p
  have t : 2*h+0 ≤ L n/2 := by linarith
  have u := a.summable m p r.speed le_rfl t
  have z₀ : 0 ≤ C := (tsum_nonneg fun _ => sq_nonneg _).trans (a.2 0)
  have ar := u.hasSum.prod_fiberwise (fun i => (u.prod_factor i).hasSum)
  exact (hasSum_le (a.row m p r.speed le_rfl t) ar
    ((thermal_list m (half_pos p)).sum.hasSum.mul_right C)).trans
      (mul_le_mul_of_nonneg_right g z₀)

end Strip

end Exterior
end YMCS.Five
end
