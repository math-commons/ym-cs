import SingleWide

/-!
# A universal one-square threshold at any finite rank ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open LimitRank

/-- The tolerance is independent of the heat family and the choice of units. -/
theorem transfer (q : 0 < p) (u : 1/2 < t) (d : 1 ≤ L) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Trace F → seed F p ≤ δ →
      ∀ x ∈ Set.Icc 1 L, ∀ y ∈ Set.Icc 1 L, score (fun s => F s x y) p t < ε := by
  by_contra! h
  let v : ℕ → ℝ := fun n => 1/((n:ℝ)+2)
  have c (n) : 0 < v n := by unfold v; positivity
  have b : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ n+2 by linarith) tendsto_natCast_atTop_atTop)
  choose G a l x i y j k using fun n => h _ (c n)
  let W := Ultrafilter.of (atTop:Filter ℕ)
  have f : Family W G p := by
    refine ⟨a,q,fun n => (l n).trans_lt ?_,?_⟩
    · exact (div_lt_one (by positivity : (0:ℝ) < (n:ℝ)+2)).mpr (by linarith)
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      ?_ l).mono_left (Ultrafilter.of_le _)
    have r : (0:ℝ) < 1/2 := by norm_num
    exact fun n => score_nn ((a n).lists r r).choose_spec (by norm_num) p
  exact e.not_ge (ge_of_tendsto' (f.scores d i j u) k)

/-- A small enough score at time 1/4 on the half-unit square supplies the
entire initial interval of the exterior iteration at time one. -/
theorem threshold (r : ℕ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Trace F → seed F (r+1) ≤ δ → startTest F r 1 M := by
  have l : 1 ≤ 2 * degree r := by unfold degree; linarith
  obtain ⟨δ,e,h⟩ := transfer (Nat.succ_pos r) (by norm_num : (1:ℝ)/2 < 1) l
    (lt_min one_pos (allowance_pos r M 1))
  refine ⟨δ,e,fun F a b x i y j X w => ?_⟩
  simp only [mul_one] at w
  have v := lt_min_iff.mp (h F a b x i y j)
  exact (restore w one_pos (Nat.succ_pos r) v.1).2.trans v.2.le

theorem finite_rank (q : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Trace F → seed F (r+1) ≤ δ → Result F r := by
  obtain ⟨δ,e,h⟩ := threshold r 1
  exact ⟨δ,e,fun _ a b => (eventual_rank a q one_pos (h _ a b)).result a⟩

#print axioms transfer
#print axioms threshold
#print axioms finite_rank

end YMCS.Five.Exterior.OneSquare
