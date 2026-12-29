import PairSource
import FiniteLevel
/-!
# A mixed clover detected by a pair and an octet at fixed level
The position may depend on the cube. A zero octet does not require division.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open XJ.Match.Cross.Gram Shell.Unpaired
open Padding Free
open Elementary (atom upright mixed mixed_sign)
open ThermalBound (Scalar)
variable {l r n : ℕ} {d : ℝ} {c : Span}

def probe01 (d : ℝ) := atom mixed ![d,d,d/2]

lemma valid01 (a : 0 < d) : Valid (probe01 d) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ i => ?_⟩
  fin_cases i <;> first | exact a | exact half_pos a

lemma fits01 (a : 0 < d) (h : d < c.size/2) : Free.Fits (probe01 d) c := by
  intro j i
  refine ⟨(valid01 a).2 j i,?_⟩
  fin_cases i <;> first | exact h | exact (half_lt_self a).trans h

theorem mixed_active (s : Scalar l r) (a : 0 < d)
    (v : 0 < ‖InfiniteBox.gram l (probe01 d) (probe01 d)‖) : Survives l := by
  by_contra q
  have u : Elementary.Constant l := (Elementary.constant_iff s).mpr q
  have x : Upper (probe01 d) := Elementary.atom_upper mixed (half_pos a)
  have y := Elementary.atom_upper mixed (u:=clock 1) one_pos
  have e : plane l (pair (probe01 d) (probe01 d)) = plane l (upright mixed 1) :=
    u.equal (upright mixed 1).labels (pair_inj x x) (pair_inj y y)
  obtain ⟨_,_,_,_,_,_,A,φ,g⟩ := construct s
  have z : Elementary.Still l mixed := le_of_not_gt fun w => q ⟨Elementary.onePoint mixed,w⟩
  have t := Elementary.signed_self g mixed one_pos
  rw [mixed_sign,one_mul] at t
  have l₀ : plane l (upright mixed 1) = 0 := by
    rw [t]
    change (‖φ (Elementary.onePoint mixed)‖:ℂ)^2 = 0
    rw [z.odd g s,norm_zero,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  simp only [InfiniteBox.gram,e,l₀,mul_zero,norm_zero,lt_self_iff_false] at v

/-- A positive comparison on arbitrarily large fixed cubes. -/
def Ratio01 (l : ℕ) (c : Span) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n : ℕ in atTop, ∃ d : ℝ, 0 < d ∧ d < c.size/2 ∧
    b * source l c (probe01 d) < pairView l (probe01 d) (2*n)

theorem ratio_signal (s : Scalar l r) (h : Ratio01 l c) : Survives l := by
  obtain ⟨b,p,w⟩ := h
  obtain ⟨E,t,g⟩ := fixed s c
  obtain ⟨n,⟨d,a,m,v⟩,u,e⟩ := (w.and_eventually (g.and (t.eventually (gt_mem_nhds p)))).exists
  have y := (abs_le.mp (u.2 (valid01 a) (fits01 a m))).2
  have i : E n * source l c (probe01 d) ≤ b * source l c (probe01 d) :=
    mul_le_mul_of_nonneg_right e.le (sqrt_nonneg _)
  exact mixed_active s a (by linarith only [v,y,i])


/-- Only an upper bound at the source cube and a lower bound at the target
cubes are requested. These constants are specific to the fixed level. -/
def Short01 (l : ℕ) (c : Span) : Prop :=
  ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
    (∀ᶠ d : ℝ in 𝓝[>] 0, d^24 * ‖free_octet l (probe01 d) c‖ ≤ K^4) ∧
    ∃ᶠ n : ℕ in atTop, ∃ᶠ d : ℝ in 𝓝[>] 0, b < d^6 * pairView l (probe01 d) (2*n)

theorem short_ratio (h : Short01 l c) : Ratio01 l c := by
  obtain ⟨K,b,p,q,u,v⟩ := h
  refine ⟨b/K,div_pos q p,v.mono ?_⟩
  intro n w
  have e : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < c.size/2 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos c.pos))]
        with x r t
      exact ⟨r,t⟩
  obtain ⟨d,a,g,i,j⟩ := (w.and_eventually (u.and e)).exists
  have m : 0 ≤ source l c (probe01 d) := sqrt_nonneg _
  have y : d^6 * source l c (probe01 d) ≤ K := by
    apply (pow_le_pow_iff_left₀ (by positivity) p.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul,source_four]
    exact g
  have z := mul_le_mul_of_nonneg_left y (div_pos q p).le
  rw [div_mul_cancel₀ _ p.ne',mul_left_comm] at z
  exact ⟨d,i,j,lt_of_mul_lt_mul_left (z.trans_lt a) (by positivity)⟩

theorem short_gap (s : Scalar l r) (h : Short01 l c) :
    Constructed l ∧ Survives l ∧ 0 < Mass.gap l ∧ Decay l (Mass.gap l) := by
  have v := ratio_signal s (short_ratio h)
  exact ⟨construct s,v,Mass.gap_pos s v,(Mass.threshold s v).mpr le_rfl⟩

#print axioms short_ratio
#print axioms short_gap
#print axioms valid01
#print axioms fits01
#print axioms mixed_active
#print axioms ratio_signal
end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
