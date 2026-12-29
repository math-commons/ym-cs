import StoredRow

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow

abbrev Map (H M : Shape) := Arrow (Site H) (Letter H) (Site M) (Letter M)
abbrev Family (H : Shape) := Site H → Series (Letter H)
def weights {s : ℝ} (hs : 0 < s) (H : Shape) (x : Site H) :=
  w (locate ∘ tail) hs.le {locate x}

/-- Hypotheses on a nonempty composed classical interval. No
hypothesis on transport of scalar interactions appears here. -/
inductive Tested {s : ℝ} (hs : 0 < s) (C d : ℝ) {M : Shape} :
    {H : Shape} → Map H M → Prop where
  | of_rows (l : ℕ+) (short : Path.ratio l ≤ d)
      (A : Axis → Links (fine l M) (Series (Letter M)))
      (link : ∀ a y j, cost (w (corner l ∘ (locate ∘ tail)) hs.le
        {resize (Path.ratio l) (locate y)}) (A a y j) ≤ min 1 (C*Path.ratio l))
      (face : ∀ a y j h, cost (w (corner l ∘ (locate ∘ tail)) hs.le
        {resize (Path.ratio l) (locate y)}) (curl (A a) y j h) ≤ C * Path.ratio l * Path.ratio l)
      (P : Map (fine l M) M) (dest : P.dest = parent l M) (rows : P.rows = atSlot tail axis color A) :
      Tested hs C d P

variable {M H : Shape} {s C a d ρ : ℝ} {P : Map H M} {F : Family H} {hs : 0 < s}

theorem Tested.move (g : Tested hs C d P) (hc : 0 ≤ C) (hρ : ρ ≠ 0)
    (h : Stored hs ρ a F) :
    ∃ e, e ≤ charge s C * d ∧ Moves P (weights hs H) (weights hs M) F e := by
  cases g with
  | of_rows l short A link face Q dest rows =>
    exact ⟨_,mul_le_mul_of_nonneg_left short charge_pos,
      invariant_interval l hs A (locate ∘ tail) F hc link face hρ h.2.1 h.2.2 Q dest rows⟩

lemma trim_stored (h : Stored hs ρ a F) (x) : trim (F x) = F x := by
  have z := h.2.1 x
  rw [Scalar.at_zero] at z
  rw [trim_eq,z,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,sub_zero]

lemma charge_ge (hs : 0 < s) (C : ℝ) : 1 ≤ charge s C :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (le_trans
    (by norm_num : (1:ℝ) ≤ 48^4) (le_max_right _ _))

end
end YMCS.AnalyticHistory
