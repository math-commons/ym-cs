import SpectralPrice

/-!
# Sum, product and quotient rules for continuation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ} {m : α → ℕ}
variable {C D δ : ℝ}


lemma Spectral.const (z : ℂ) : Spectral (fun _ => z) := by
  intro _ _
  refine ⟨‖z‖,norm_nonneg _,?_⟩
  intro d _ S a L δ _ q
  have l := q 1 ⟨zero_le_one,le_rfl⟩
  simp only [Complex.ofReal_one,one_pow,mul_one] at l
  rw [← sum_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

lemma Spectral.add (p : Spectral f) (q : Spectral g) : Spectral (fun s => f s + g s) := by
  intro r h
  obtain ⟨C,c,l⟩ := p r h
  obtain ⟨D,e,t⟩ := q r h
  refine ⟨C+D,add_nonneg c e,?_⟩
  intro d u S a L δ b v
  simp only [mul_add,sum_add_distrib,add_mul]
  exact (norm_add_le ..).trans (add_le_add (l d u S a L δ b v) (t d u S a L δ b v))

lemma Spectral.mul (p : Spectral f) (q : Spectral g) : Spectral (fun s => f s * g s) := by
  intro r h
  obtain ⟨C,c,l⟩ := p r h
  obtain ⟨D,e,t⟩ := q r h
  refine ⟨C*D,mul_nonneg c e,?_⟩
  intro d u S a L δ b v
  have m (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖∑ i ∈ S, (a i * g (r+(L i:ℝ)*d)) * (x:ℂ)^(L i)‖ ≤ D*δ := by
    have y := t d u S (fun i => a i * (x:ℂ)^L i) L δ b (by
      intro y hy
      have h := v (x*y) ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
      simpa only [Complex.ofReal_mul,mul_pow,mul_assoc] using h)
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) y
    intro i _
    ring
  rw [mul_assoc C]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
    (l d u S _ L _ (mul_nonneg e b) m)
  intro i _
  ring

theorem Spectral.extendible (p : Spectral f) : Extendible f := by
  intro r h
  obtain ⟨C,c,l⟩ := p r h
  refine ⟨C^2,?_⟩
  intro d u n _
  have v := l d u (range (2*n+1+1)) (fun i => (coeffAt n i:ℂ)) (freeAt 0 1 n)
    ((1/2)^n) (by positivity) (by
      intro x hx
      have e := extrapolation 0 1 n x hx
      rw [pow_zero,mul_one] at e
      simpa only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sum,
        Complex.norm_real,Real.norm_eq_abs] using e)
  rw [record_eq 0 1 n (fun j => f (r+(j:ℝ)*d))] at v
  simp only [zero_add,mul_one] at v
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) v 2

/-- A nonvanishing common denominator with a polynomial bound on both parts. -/
def Fractional (f : ℝ → ℂ) :=
  ∃ w : ℝ → ℂ, (∀ s, 0 < s → w s ≠ 0) ∧ Spectral w ∧ Spectral (fun s => w s * f s)

lemma Fractional.const (z : ℂ) : Fractional (fun _ => z) := by
  exact ⟨fun _ => 1,fun _ _ => one_ne_zero,Spectral.const _,Spectral.const _⟩

lemma Fractional.add (p : Fractional f) (q : Fractional g) :
    Fractional (fun s => f s + g s) := by
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨u,v,x,y⟩ := q
  refine ⟨_,fun s e => mul_ne_zero (b s e) (v s e),c.mul x,?_⟩
  convert (d.mul x).add (c.mul y) using 1
  funext s
  ring

lemma Fractional.mul (p : Fractional f) (q : Fractional g) :
    Fractional (fun s => f s * g s) := by
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨u,v,x,y⟩ := q
  refine ⟨_,fun s e => mul_ne_zero (b s e) (v s e),c.mul x,?_⟩
  convert d.mul y using 1
  funext s
  ring

theorem Fractional.unique (p : Fractional f) (q : Fractional g) (l : 0 < t)
    (h : ∀ s, 0 < s → s < t → f s = g s) : ∀ s, 0 < s → f s = g s := by
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨u,v,x,y⟩ := q
  have m := interval_unique (x.mul d).extendible (c.mul y).extendible l (by
    intro s e r
    rw [h s e r]; ring)
  intro s e
  have g₀ := m s e
  rw [mul_left_comm] at g₀
  exact mul_left_cancel₀ (v s e) (mul_left_cancel₀ (b s e) g₀)

#print axioms Spectral.const
#print axioms Spectral.add
#print axioms Spectral.mul
#print axioms Spectral.extendible
#print axioms Fractional.const
#print axioms Fractional.add
#print axioms Fractional.mul
#print axioms Fractional.unique

end YMCS.Marked.XJ.Match.GapContinuation
