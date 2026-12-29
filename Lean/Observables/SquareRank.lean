import SquareFactor

/-!
# Restoring the full log trace and the thermal multiplicity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}

lemma pref_scale (h : 0 < d) : (d:ℝ) * pref 1 ≤ pref d := by
  have u : (d:ℝ) ≤ d.factorial := by
    have e : d ≤ d.factorial := by
      cases d with
      | zero => omega
      | succ j =>
        rw [Nat.factorial_succ]
        exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
    exact_mod_cast e
  have v : (1:ℝ) ≤ d := by exact_mod_cast h
  rw [show pref 1 = 16 by norm_num [pref,degree],pref,degree_cast]
  push_cast
  nlinarith only [u,mul_nonneg (sub_nonneg.mpr v) (Nat.cast_nonneg (α:=ℝ) d.factorial)]

lemma restore_full (p : 0 < d) (h : Fast (reduced F d) z 1 (pref 1) μ) :
    Fast F z d (pref d) μ := by
  have j : 0 < (d:ℝ) := by exact_mod_cast p
  intro K
  filter_upwards [h K] with L v
  intro t ht x hx y hy
  have e : LimitRank.Z F z t x y = (d:ℝ)*LimitRank.Z (reduced F d) z t x y := by
    rw [LimitRank.Z,LimitRank.Z,LimitRank.excess,LimitRank.excess,reduced,sub_right_comm,
      exp_sub _ (log d),exp_log j,mul_div_cancel₀ _ j.ne']
  have b := v t ht x hx y hy
  rw [CloseAt,Nat.cast_one] at b
  rw [CloseAt,e,← mul_sub_one,abs_mul,abs_of_pos j]
  exact (mul_le_mul_of_nonneg_left b j.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pref_scale p) (exp_pos _).le)

def Ranked (l d : ℕ) (α : ℝ) :=
  0 < d ∧ 0 < α ∧ (∃ P z, Replicas.Profile l P ∧
    ∀ μ, 0 < μ → μ < α → Fast (Stress.rect P) z d (pref d) μ) ∧
  Constructed l ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : CommonTime.Flow E} {φ : StateWord → E}, Theory l A φ →
    CommonTime.Gap A α ∧ FiniteDimensional ℂ (fixedSpace A) ∧
      1 ≤ Module.finrank ℂ (fixedSpace A) ∧ Module.finrank ℂ (fixedSpace A) ≤ d^2) ∧
  (Survives l ↔ ∃ x, Detected (boxSignal l x))

theorem certify_rank (f : Replicas.Profile l P) (p : 0 < d) (v : 0 < α)
    (w : ∀ μ, 0 < μ → μ < α → Fast (Stress.rect P) z d (pref d) μ) :
    Ranked l d α := by
  have s : ThermalBound.Scalar l d :=
    ⟨_,_,d,_,f,p,le_rfl,half_pos v,w _ (half_pos v) (half_lt_self v)⟩
  have a := close_decay (l:=l) v (fun μ q j => trace_decay f (w μ q j) p q)
  exact ⟨p,v,⟨P,z,f,w⟩,construct s,fun {_} _ _ _ {_} {_} t =>
    ⟨(t.gap α v).mpr a,t.vacuum_dimension s⟩,detected_signal s⟩

theorem copies_gap (a : Candidate 1 l P) (h : 0 < d) (b : Copies (Stress.rect (relative P 1)) d)
    (c : 0 < R) (p : 0 < ε) (u : ε ≤ 1/14)
    (m : 1-ε ≤ (d:ℝ) * purity (box P R) 2 2) : Ranked l d (squareRate R ε) := by
  obtain ⟨j,f⟩ := Stress.relative_data a
  have q := b.trace h j.trace
  have e := square_rate_pos c p u
  have g : defect (reduced (Stress.rect (relative P 1)) d) R ≤ ε := by
    rw [reduced_defect _ h,price_defect,sub_sub_cancel]
    linarith only [m]
  have w : SquareAt (reduced (Stress.rect (relative P 1)) d) R (squareRate R ε) := by
    refine ⟨c,e,g.trans u,g.trans ?_⟩
    rw [squareRate,neg_mul,div_mul_cancel₀ _ c.ne',exp_neg,exp_log (by positivity),inv_div]
    exact le_of_eq (by ring)
  exact certify_rank f h e (fun _ v k => restore_full h (w.fast q v k))

#print axioms pref_scale
#print axioms restore_full
#print axioms certify_rank
#print axioms copies_gap

end YMCS.Five.Exterior.Slab
