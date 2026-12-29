import FiveCount

/-! Continuity on real periods pins the same integer over the whole spatial square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

section Connected
variable {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} {r : ℝ} {D : ℕ}

lemma half_excluded {j d : ℕ} (h : |(d:ℝ) - (j+1/2:ℝ)| < 1/2) : False := by
  rcases le_or_gt d j with a|a
  · have b : (d:ℝ) ≤ j := by exact_mod_cast a
    linarith [(abs_lt.mp h).1]
  have b : (j:ℝ)+1 ≤ d := by exact_mod_cast (show j+1 ≤ d from a)
  linarith [(abs_lt.mp h).2]

theorem pin_integer (s : IsPreconnected K) (c : ContinuousOn f K)
    (lo : ∀ x ∈ K, 1 ≤ f x) (nr : 0 ≤ r)
    (near : ∀ x ∈ K, ∃ d : ℕ, |(d:ℝ)-f x| ≤ r*f x)
    (small : r*((D:ℝ)+1/2) < 1/2)
    {o : α} (a : o ∈ K) (h : f o < D+1/2) :
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ x ∈ K, |(d:ℝ)-f x| ≤ r*f x ∧
      ∀ j : ℕ, |(j:ℝ)-f x| ≤ r*f x → j = d := by
  have avoid (j : ℕ) (e : j ≤ D) (x : α) (hx : x ∈ K) (v : f x = j+1/2) : False := by
    obtain ⟨l,b⟩ := near x hx
    rw [v] at b
    exact half_excluded (j := j) (d := l) (b.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast e : (j:ℝ) ≤ D) _) nr) small))
  have cap (x : α) (hx : x ∈ K) : f x < D+1/2 := by
    by_contra! e
    obtain ⟨y,hy,v⟩ := s.intermediate_value a hx c ⟨h.le,e⟩
    exact avoid D le_rfl y hy v
  have half (x : α) (hx : x ∈ K) {j : ℕ} (hj : |(j:ℝ)-f x| ≤ r*f x) :
      |(j:ℝ)-f x| < 1/2 := hj.trans_lt (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (cap x hx).le nr) small)
  have same (x y : α) (hx : x ∈ K) (hy : y ∈ K) (i j : ℕ)
      (p : |(i:ℝ)-f x| ≤ r*f x) (q : |(j:ℝ)-f y| ≤ r*f y) : j ≤ i := by
    by_contra! e
    have t := abs_lt.mp (half x hx p)
    have u := abs_lt.mp (half y hy q)
    have m : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from e)
    have b : i ≤ D := by
      have : (i:ℝ) < (D:ℝ)+1 := by linarith [cap x hx]
      exact Nat.le_of_lt_succ (by exact_mod_cast this)
    obtain ⟨z,hz,v⟩ := s.intermediate_value hx hy c
      (show (i:ℝ)+1/2 ∈ Set.Icc (f x) (f y) from ⟨by linarith,by linarith⟩)
    exact avoid i b z hz v
  obtain ⟨d,p⟩ := near o a
  have t := abs_lt.mp (half o a p)
  have b : (d:ℝ) < (D:ℝ)+1 := by linarith
  have m : 0 < (d:ℝ) := by linarith [lo o a]
  refine ⟨d,by exact_mod_cast m,Nat.le_of_lt_succ (by exact_mod_cast b),?_⟩
  intro x hx
  have u (j : ℕ) (q : |(j:ℝ)-f x| ≤ r*f x) : j = d :=
    le_antisymm (same o x a hx d j p q) (same x o hx a j d q p)
  obtain ⟨l,q⟩ := near x hx
  exact ⟨u l q ▸ q,u⟩
end Connected

abbrev square := band ×ˢ band
def errorRatio (F : Box) := 4*(exp (8*delta F)-1)
def onSquare (F : Box) (v : ℝ × ℝ) := purityInv F v.1 v.2

variable {F : Box} {D : ℕ} {x y : ℝ}

lemma Trace.near (w : Trace F) (a : x ∈ band) (b : y ∈ band) :
    1 ≤ purityInv F x y ∧ ∃ j : ℕ,
      |(j:ℝ)-purityInv F x y| ≤ errorRatio F * purityInv F x y := by
  obtain ⟨z,u⟩ := w.moments (pos a) (pos b)
  obtain ⟨j,_,q⟩ := u.count
  refine ⟨u.one_le,j,q.trans ?_⟩
  rw [errorRatio,mul_assoc, mul_comm (exp (8*delta F)-1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (exp_le_exp.mpr (w.curved.line_bound a b).2) le_rfl) u.positive.le)
    (by norm_num)

lemma Trace.base (w : Trace F) :
    purityInv F 1 1 ≤ exp (logB F + 4*delta F) := by
  have q := (w.curved.line_bound b1 b1).2
  unfold purityInv logB
  unfold bend at q
  exact exp_le_exp.mpr (by linarith only [q,w.turn (pos b1) (pos b1) (pos b3)])

theorem Trace.common_count (w : Trace F) (c : ContinuousOn (onSquare F) square)
    (small : errorRatio F * ((D:ℝ)+1/2) < 1/2)
    (base : exp (logB F + 4*delta F) < (D:ℝ)+1/2) :
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ x ∈ band, ∀ y ∈ band,
      |(d:ℝ)-purityInv F x y| ≤ errorRatio F * purityInv F x y ∧
      ∀ j : ℕ, |(j:ℝ)-purityInv F x y| ≤ errorRatio F * purityInv F x y → j = d := by
  have h : 0 ≤ errorRatio F := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (by norm_num) w.curved.nonneg)))
  obtain ⟨d,p,q,u⟩ := pin_integer (isPreconnected_Icc.prod isPreconnected_Icc) c
    (fun _ a => (w.near a.1 a.2).1) h (fun _ a => (w.near a.1 a.2).2) small
      (o := (1,1)) ⟨b1,b1⟩ (w.base.trans_lt base)
  exact ⟨d,p,q,fun x a y b => u (x,y) ⟨a,b⟩⟩

end YMCS.Five
end
