import LevelDecay
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

lemma HeatList.head_le (h : HeatList f X) (b : HeatList g Y)
    (e : ∀ m < j, X m = Y m) (d : ∃ᶠ t in atTop, f t = g t) : X j ≤ Y j := by
  by_contra! r
  obtain ⟨t,l,v,w⟩ := (d.and_eventually (dominates (b.1 j) r (rest Y j 1))).exists
  have p := zero_lt_one.trans v
  have z := h.rest_lower j p
  rw [h.compare_rest b e p l] at z
  exact w.not_ge (z.trans (b.rest_upper j v.le))

theorem HeatList.unique (h : HeatList f X) (b : HeatList g Y)
    (d : ∃ᶠ t in atTop, f t = g t) : X = Y := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j a =>
    exact le_antisymm (h.head_le b a d) (b.head_le h
      (fun m e => (a m e).symm) (d.mono fun _ t => t.symm))

theorem HeatList.identify (h : HeatList f X) (b : HeatList g Y)
    (d : ∃ᶠ t in atTop, f t = g t) (p : 0 < t) : f t = g t := by
  have e := h.unique b d
  subst Y
  exact Real.exp_injective ((h.2.2 _ p).unique (b.2.2 _ p))

end
end YMCS.Torus.ShortTrace
