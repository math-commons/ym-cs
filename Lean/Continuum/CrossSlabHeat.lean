import CrossSlabRank

/-!
# Energy exclusion above a trial band

X is the existing ground-unshifted heat list. The norm of the transfer
over the chosen time may include an arbitrary positive scalar. A list
ending inside the trial band passes without exhibiting null eigenvectors.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

open scoped InnerProductSpace

def Above (X : ℕ → ℝ) (r : ℕ) (M : ℝ) :=
  ∀ i, r ≤ i → 0 < X i → M ≤ ShortTrace.energy X i - ShortTrace.energy X 0

def Witness (X : ℕ → ℝ) (r : ℕ) (M : ℝ) :=
  0 < X r →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B) (_ : FiniteDimensional ℂ B)
      (T Q S : E →L[ℂ] E) (R : E →ₗ[ℂ] B) (v : Fin (r+1) → E)
      (τ L D f h b : ℝ),
      0 < τ ∧ 0 < L ∧ 0 < D ∧ D ≤ L ∧ 0 ≤ f ∧ Module.finrank ℂ B ≤ r ∧
      Sym T ∧ Cuts Q S R ∧ Estimates T Q S D f h b ∧
      top f h b ≤ Real.exp (-M*τ) ∧ Orthonormal ℂ v ∧
      ∀ i, T (v i) = ((L * thermal X τ i.val : ℝ) : ℂ) • v i

lemma term_eq (a : HeatList g X) {i : ℕ} (u : 0 < X i) (t : ℝ) :
    thermal X t i = exp (-t * (ShortTrace.energy X i - ShortTrace.energy X 0)) := by
  rw [mul_sub,exp_sub,heat_term u,heat_term a.top]
  rfl

lemma transfer_test (a : HeatList g X) (p : 0 < τ)
    (b : thermal X τ r ≤ exp (-M*τ)) : Above X r M := by
  intro i j v
  have h := ((thermal_list a p).order j).trans b
  rw [term_eq a v,Real.exp_le_exp] at h
  apply le_of_mul_le_mul_left _ p
  linarith

theorem Witness.above (w : Witness X r M) (a : HeatList g X) : Above X r M := by
  by_cases u : 0 < X r
  · obtain ⟨E,e,i,B,b,m,d,T,Q,S,R,v,τ,L,D,f,h,z,p,l,q,y,o,n,c,s,t,k,j,g⟩ := w u
    have H := operator_contraction n s c q.le t j g (x:=L * thermal X τ r)
      (fun i => mul_le_mul_of_nonneg_left ((thermal_list a p).order (Nat.le_of_lt_succ i.isLt)) l.le)
      y o
    exact transfer_test a p (le_of_mul_le_mul_left
      (H.trans (mul_le_mul_of_nonneg_left k l.le)) l)
  intro i h z
  exact (u (z.trans_le (a.2.1 h))).elim

lemma Above.term (z : Above X r M) (a : HeatList g X) (p : 0 < t)
    {i : ℕ} (j : r ≤ i) : thermal X t i ≤ exp (-M*t) := by
  rcases (a.1 i).eq_or_lt with h|h
  · rw [thermal,← h,Real.zero_rpow p.ne',zero_div]
    exact (exp_pos _).le
  rw [term_eq a h,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (z i j h) p.le]

theorem above_iff (a : HeatList g X) (p : 0 < τ) :
    Above X r M ↔ thermal X τ r ≤ exp (-M*τ) := by
  exact ⟨fun z => z.term a p le_rfl,transfer_test a p⟩

end YMCS.Five.Exterior.Slab
