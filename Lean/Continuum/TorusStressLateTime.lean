import TorusStressCutTail
/-! Exponential suppression of the entire tail, uniform in every time count of physical length at least two. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

variable {d : ℕ} {μ C : ℝ} {q : Mesh 1}

lemma ref_le_two (q : Mesh 1) : q.a * q.ref.val ≤ 2 := by
  have b := (abs_le.mp q.nearest).2
  have u : (2:ℝ) ≤ q.ref.val := by exact_mod_cast q.ref_count
  linarith [mul_le_mul_of_nonneg_left u q.pos.le]

lemma late_bound (a : suppressed k d μ q) (m : 0 < μ)
    (c : rawMass k q q.ref.val < C) (p : 2 ≤ q.a * n) :
    rawTail k q d n ≤ C * exp (-μ*(q.a*n - 2)) ∧
    rawMass k q n ≤ d + C * exp (-μ*(q.a*n - 2)) := by
  have r : q.ref.val ≤ n :=
    by exact_mod_cast (le_of_mul_le_mul_left ((ref_le_two q).trans p) q.pos)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le r
  have v := raw_later a j
  have g : -μ*(q.a*j) ≤ -μ*(q.a*((q.ref.val+j:ℕ):ℝ) - 2) := by
    rw [Nat.cast_add,mul_add]
    exact mul_le_mul_of_nonpos_left (by linarith [ref_le_two q]) (neg_nonpos.mpr m.le)
  have u := v.trans (mul_le_mul c.le (exp_le_exp.mpr g) (exp_pos _).le
    (le_trans (tsum_nonneg fun i => pow_nonneg (direct_bounds k q i).1 _) c.le))
  exact ⟨u,(raw_trapped k q d (q.ref_count.trans (Nat.le_add_right _ _))).2.trans
    (add_le_add_right u _)⟩

def LateBound (k : ℤ) (d : ℕ) (μ C : ℝ) (q : Mesh 1) :=
  ∀ n : ℕ, 2 ≤ q.a * n →
    rawTail k q d n ≤ C * exp (-μ*(q.a*n - 2)) ∧
    rawMass k q n ≤ d + C * exp (-μ*(q.a*n - 2))

theorem compact_late (k : ℤ) {V : Region} (c : IsCompact V) (e : V ⊆ spatial) :
    ∃ (d : ℕ) (μ C : ℝ), 0 < μ ∧ 0 < C ∧ Near V (LateBound k d μ C) := by
  obtain ⟨d,u⟩ := compact_cutoff k c e
  obtain ⟨μ,p,v⟩ := cutoff_free u
  obtain ⟨C,r,a⟩ := mass_cap k c e
  obtain ⟨ε,b,f⟩ := v.meet a
  refine ⟨d,μ,C,p,r,ε,b,fun w g q h i _ s => ?_⟩
  exact late_bound (f w g q h i).1 p (f w g q h i).2 s

end YMCS.Marked.Stress
end
