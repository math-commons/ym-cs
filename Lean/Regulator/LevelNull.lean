import LevelOctave
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

lemma Octave.symm (a : Octave f h) : Octave h f := by
  intro L p
  linarith only [a L p]

lemma Octave.reduce (u : Octave f h) (a : Growth f) (b : Growth h)
    (q : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ L : Period, (∀ i, R ≤ L i) →
      f L - h L ≤ (1/2:ℝ)^n*(C*walls L) := by
  obtain ⟨C,d,u₁⟩ := a R q
  obtain ⟨_,_,u₂⟩ := b R q
  refine ⟨C,d,?_⟩
  intro n
  induction n with
  | zero =>
    intro L e
    rw [pow_zero,one_mul]
    exact (sub_le_self _ (u₂ L e).1).trans (u₁ L e).2
  | succ n ih =>
    intro L e
    have p : L ∈ sizes := fun i => q.trans_le (e i)
    have m := ih (twice L) (fun i => by unfold twice; linarith [e i])
    rw [← u L p,show walls (twice L) = 4*walls L by unfold walls twice; ring] at m
    rw [pow_succ]
    linarith only [m]

lemma Octave.le (u : Octave f h) (a : Growth f) (b : Growth h) (p : L ∈ sizes) :
    f L ≤ h L := by
  let R := min (L 0) (min (L 1) (L 2))
  have q : 0 < R := lt_min (p 0) (lt_min (p 1) (p 2))
  have e (i) : R ≤ L i := by fin_cases i <;> simp [R]
  obtain ⟨C,_,g⟩ := u.reduce a b q
  have j := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num)).mul_const (C*walls L)
  rw [zero_mul] at j
  exact sub_nonpos.mp (ge_of_tendsto j (Eventually.of_forall fun n => g n L e))

theorem DoubleTest.global (e : DoubleTest f h U V W)
    (a : Traces f) (b : Traces h) (s : Growth f) (d : Growth h)
    (u : Determines U) (v : Determines V) (w : Determines W) :
    Set.EqOn f h sizes := by
  have c := e.octave a b u v w
  exact fun _ p => le_antisymm (c.le s d p) (c.symm.le d s p)

end
end YMCS.Torus.ObservationGrid
