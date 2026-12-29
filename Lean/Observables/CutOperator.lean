import CutScore
import CutActual

/-!
# Integrated contraction and the ordered heat list of the physical regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


open Strip.Cutoff
variable {K : Strip.Cutoff.Panel} {δ t M a b d η L : ℝ} {m r : ℕ}
  {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  {R : V K →ₗ[ℂ] B}

/-- A trial Rayleigh quotient gives the denominator. No spectral
projector of the full transfer is needed in the hypotheses. -/
theorem restriction_power (p : 0 < t) (c : ℝ) (j : 0 < m)
    (q : Module.finrank ℂ B ≤ r) {u : V K} (n : ‖u‖ = 1)
    (k : 0 < L) (y : L ≤ (⟪u,tick K m u⟫_ℂ).re)
    (bnd : Restricted (tick K m) R d) (h : d ≤ L * exp (-M*(t*m))) :
    weights K c t r ≤ exp (-M)*weights K c t 0 := by
  rcases (weights_nn K c t r).eq_or_lt with e|v
  · rw [← e]
    exact mul_nonneg (exp_pos _).le (weights_nn ..)
  have l := card_of_positive p v
  have e := y.trans (tick_rayleigh K m u)
  rw [n,one_pow,mul_one] at e
  have w := k.trans_le e
  let s : Fin (r+1) → Fin (Fintype.card K.J) := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective s := fun i j h =>
    Fin.ext (congrArg (fun j : Fin (Fintype.card K.J) => j.val) h)
  let z := (frame K) ∘ listing K ∘ s
  have g : Orthonormal ℂ z := (frame K).orthonormal.comp _ ((listing K).injective.comp inj)
  have eg (i : Fin (r+1)) :
      tick K m (z i) = ((Strip.Cutoff.raw K i.val ^ m : ℝ):ℂ) • z i := by
    have a := (s i).isLt
    change i.val < Fintype.card K.J at a
    simp only [z,Function.comp_apply,tick_eigen,Strip.Cutoff.raw,pad,dif_pos a,s]
  have o : Antitone (Strip.Cutoff.raw K) := pad_down (fun _ => (basis K).nn _) (sorted K)
  have a := minmax (x:=Strip.Cutoff.raw K r ^ m) q bnd g eg fun i =>
    pow_le_pow_left₀ (raw_nn K r) (o (Nat.le_of_lt_succ i.isLt)) m
  have j₀ : 0 < weights K c t 0 := v.trans_le (weights_sorted K c p (Nat.zero_le _))
  have i : thermal (weights K c t) (t*m) r ≤ exp (-M*(t*m)) := by
    apply le_of_mul_le_mul_left _ w
    rw [tick_ratio p c w]
    exact a.trans (h.trans (mul_le_mul_of_nonneg_right e (exp_pos _).le))
  rw [thermal,div_le_iff₀ (rpow_pos_of_pos j₀ _),Real.exp_mul,
    ← Real.mul_rpow (exp_pos _).le j₀.le] at i
  exact (rpow_le_rpow_iff v.le (mul_pos (exp_pos _) j₀).le (by positivity)).mp i

def OperatorTest (K : Strip.Cutoff.Panel) (t : ℝ) (r : ℕ) (M : ℝ) :=
  Fintype.card K.J ≤ r ∨
  ∃ (m : ℕ) (u : V K) (L a b δ η : ℝ)
    (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B) (_ : FiniteDimensional ℂ B)
    (R : V K →ₗ[ℂ] B) (ι : Type) (_ : Fintype ι) (p : ι → ℝ)
    (G : ι → V K → V K) (C : ι → V K → V K),
    0 < m ∧ ‖u‖ = 1 ∧ 0 < L ∧ L ≤ (⟪u,tick K m u⟫_ℂ).re ∧
    Module.finrank ℂ B ≤ r ∧ LocalCost p G (tick K m) C a b ∧ Comparison p G R δ η ∧
    a+b*(1-δ*(1-2*η)) ≤ L*exp (-M*(t*m))

theorem OperatorTest.bound (p : 0 < t) (c : ℝ) (o : OperatorTest K t r M) :
    weights K c t r ≤ exp (-M)*weights K c t 0 := by
  obtain a|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,n,k,y,q,bnd,e,h⟩ := o
  · rcases (weights_nn K c t r).eq_or_lt with u|v
    · rw [← u];exact mul_nonneg (exp_pos _).le (weights_nn ..)
    exact (a.not_gt (card_of_positive p v)).elim
  exact restriction_power p c j q n k y (bnd.restrict e) h

#print axioms restriction_power
#print axioms OperatorTest.bound

end YMCS.Five.Exterior.Slab.Integrated
