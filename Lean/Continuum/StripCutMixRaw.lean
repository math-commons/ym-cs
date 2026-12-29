import StripCutMixSamples
/-! Characterize a strict interval on the selected limit by inequalities on the original signed expectations with arbitrarily small slack. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def margin (E : ℝ → Table) (m : ℝ) (n j : ℕ) (D : Finset ℕ) (z : ℕ → ℂ) :=
  exp (-(n:ℝ)*m) * (form D z (E 1)).re -
    ((form D z (E (n+1))).re - (form D z (E (j+1))).re)

lemma margin_limit {A : ℕ → ℝ → Table} (m : ℝ) (n j : ℕ) (D : Finset ℕ) (z : ℕ → ℂ)
    (h : ∀ b : ℝ, 0 < b → b ≤ (n:ℝ)+j+1 → ∀ i l,
      Tendsto (fun r => A r b i l) atTop (𝓝 (E b i l))) :
    Tendsto (fun r => margin (A r) m n j D z) atTop (𝓝 (margin E m n j D z)) := by
  have t := fun b p a => Complex.continuous_re.continuousAt.tendsto.comp
    (form_limit D z (h b p a))
  exact ((t 1 one_pos (by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j])).const_mul _).sub
    ((t _ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])).sub
      (t _ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])))

lemma margin_iff (p : Spectral E μ) (m : ℝ) :
    Samples E m ↔ ∀ n j D z, 0 ≤ margin E m n j D z := by
  unfold Samples positive
  refine forall_congr' fun n => forall_congr' fun j => forall_congr' fun D => forall_congr' fun z => ?_
  obtain ⟨ρ,q⟩ := p D z
  rw [sub_form,scale_form,sub_form,margin,q.value _ one_pos,q.value _ (by positivity),
    q.value _ (by positivity),← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.zero_le_real]
  simp

def LatticeTest (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (m : ℝ) :=
  ∀ n j D z, ∀ δ : ℝ, δ < 0 → ∀ᶠ i in atTop, ∀ᶠ r in atTop,
    δ < margin (fun b => sample g k U (φ i) b (σ (φ i) r)) m n j D z

theorem Iteration.test_iff (w : Iteration g k U μ σ φ Z E) (l : Tendsto L atTop atTop) (m : ℝ) :
    Spectral E (2*m) ↔ LatticeTest g k U σ φ m := by
  rw [w.spectral.gap_iff,margin_iff w.spectral]
  have h (n j : ℕ) (D : Finset ℕ) (z : ℕ → ℂ) :
      ∀ᶠ i in atTop, Tendsto (fun r =>
        margin (fun b => sample g k U (φ i) b (σ (φ i) r)) m n j D z)
          atTop (𝓝 (margin (Z (φ i)) m n j D z)) := by
    filter_upwards [(l.comp w.volume.tendsto_atTop).eventually
      (eventually_gt_atTop ((n:ℝ)+j+1))] with i v
    exact margin_limit _ _ _ _ _ (fun b p a => w.inner (φ i) b p (a.trans_lt v))
  have t := fun n j D z => margin_limit (A := Z ∘ φ) m n j D z (fun b p _ => w.outer b p)
  constructor
  · intro y n j D z δ a
    filter_upwards [h n j D z,(t n j D z).eventually
      (lt_mem_nhds (a.trans_le (y n j D z)))] with i u c
    exact u.eventually (lt_mem_nhds c)
  intro y n j D z
  by_contra! a
  obtain ⟨δ,b,c⟩ := exists_between a
  refine b.not_ge (ge_of_tendsto (t n j D z) ?_)
  filter_upwards [h n j D z,y n j D z δ c] with i u v
  exact ge_of_tendsto u (v.mono fun _ k => k.le)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
