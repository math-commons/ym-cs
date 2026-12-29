import TorusStressVariation
/-! A bounded sequence cannot decrease by more than the prescribed amount at every successive factor of three. -/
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

open Real Five.Exterior Five.Exterior.LimitRank Shell.LocalPhase
variable {S : Spectrum D} {r d : ℕ} {C B T R H δ ε K s : ℝ}

lemma small_drop {N : ℕ} (g : ℕ → ℝ) (b : g 0 ≤ C) (e : 0 ≤ g N)
    (v : C < N*δ) : ∃ i < N, g i - g (i+1) ≤ δ := by
  by_contra! m
  have a (n : ℕ) (y : n ≤ N) : (n:ℝ)*δ ≤ g 0 - g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),m n y]
  linarith only [v,b,e,a N le_rfl]

lemma Inner.plateau {N : ℕ} (h : Inner S B T C z ((3:ℝ)^N*B) δ)
    (q : 3*C < N*δ) :
    ∃ s, B ≤ s ∧ 3*s ≤ (3:ℝ)^N*B ∧
      LimitRank.excess D z s s s - LimitRank.excess D z (3*s) (3*s) (3*s) ≤ δ := by
  let u (n : ℕ) := (3:ℝ)^n * B
  let g (n : ℕ) := LimitRank.excess D z (u n) (u n) (u n)
  have a : Monotone u := fun i j v =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) v) h.pos.le
  have m (n : ℕ) (e : n ≤ N) : u n ∈ Set.Icc B T :=
    ⟨by simpa [u] using a (Nat.zero_le n),(a e).trans h.inner⟩
  have i := m 0 (Nat.zero_le _)
  have j := m N le_rfl
  obtain ⟨n,v,b⟩ := small_drop g (h.bound_box i i i).2 (h.bound_box j j j).1 q
  have f : u (n+1) = 3*u n := by unfold u; rw [pow_succ']; ring
  refine ⟨u n,(m n v.le).1,?_,?_⟩
  · rw [← f]
    exact a v
  rw [← f]
  exact b

end YMCS.Marked.Stress
end
