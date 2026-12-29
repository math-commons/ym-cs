import RealHistory

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {s a ε B : ℝ} {hs : 0 < s} {H M : Shape}

/-- The reference map only has to contract the slots. The second
map can use the whole disk. Neither map need preserve gauge pairs here. -/
structure CloseMaps (hs : 0 < s) (A ε : ℝ) (P Q : Map H M) : Prop where
  map : ∀ F b, 0 ≤ b → fits hs F b → fits hs (P.run F) (A*b)
  diff : ∀ F b, 0 ≤ b → fits hs F b → fits hs (Q.run F - P.run F) (A*ε*b)

variable (l : ℕ+)

def cellCost (s : ℝ) (l : ℕ+) := (l.val:ℝ)^3 * Real.exp (s*3)

def atEdge (hs : 0 < s) (i : Letter (fine l M)) :=
  w (corner l ∘ (locate ∘ tail (M := M))) hs.le
    {resize (Path.ratio l) (locate (tail i))}

variable (P Q : Map (fine l M) M) (hp : P.dest = parent l M) (hq : Q.dest = parent l M)
    (room : a < 1) (ep : 0 ≤ ε)
    (linear : ∀ i, cost (atEdge l hs i) (P.rows i) ≤ a)
    (actual : ∀ i, cost (atEdge l hs i) (Q.rows i) ≤ 1)
    (near : ∀ i, cost (atEdge l hs i) (P.rows i - Q.rows i) ≤ ε)

private theorem payCell (hs : 0 < s) (y : Site M)
    (G : Site (fine l M) → Series (Letter M)) (hb : 0 ≤ B)
    (small : ∀ x, cost (w (corner l ∘ (locate ∘ tail)) hs.le
      {resize (Path.ratio l) (locate x)}) (G x) ≤ B) :
    cost (weights hs M y) (trim (∑ x ∈ univ.filter (fun x => parent l M x = y), G x))
      ≤ cellCost s l * B := by
  let E := univ.filter fun x => parent l M x = y
  refine (no_loss _ _).trans ((sumCost _ _ _).trans ?_)
  have he : (E.card : ℝ) ≤ (l.val:ℝ)^3 := by exact_mod_cast cube l y
  calc
    _ ≤ ∑ _ ∈ E, Real.exp (s*3) * B := by
      refine sum_le_sum fun x hx => ?_
      have h := (shiftCost l (locate ∘ tail) hs.le x (G x)).trans
        (mul_le_mul_of_nonneg_left (small x) (Real.exp_pos _).le)
      rw [(mem_filter.mp hx).2] at h
      exact h
    _ = E.card * (Real.exp (s*3) * B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [cellCost,mul_assoc]; exact mul_le_mul_of_nonneg_right he (by positivity)

private lemma byParent (P : Map (fine l M) M) (h : P.dest = parent l M)
    (F : Family (fine l M)) (y : Site M) :
    P.run F y = trim (∑ x ∈ univ.filter (fun x => parent l M x = y), subst (F x) P.rows) := by
  rw [fromRow,h]
  congr 2
  ext x
  simp only [mem_filter]

theorem fits_weaken {F : Family H} (f : fits hs F a) (h : a ≤ B) : fits hs F B :=
  fun j => (f j).trans h

lemma fits_plus {F G : Family H} (f : fits hs F a) (g : fits hs G B) :
    fits hs (F+G) (a+B) :=
  fun j => (addCost _ _ _).trans (add_le_add (f j) (g j))

set_option maxHeartbeats 900000 in
include hp hq room ep linear actual near in
theorem from_links (hc : cellCost s l ≤ B) : CloseMaps hs B (ε / (1-a)) P Q := by
  have sh (u v : Point (fine l M) 1) :
      s * dist (resize (Path.ratio l) u) (resize (Path.ratio l) v) ≤ s * dist u v := by
    rw [scaled (ratio_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg (ratio_one _)) hs.le
  let p := corner l ∘ (locate ∘ (tail (M := M)))
  constructor
  · intro F b hb paid y
    rw [byParent l P hp]
    refine le_trans (payCell l hs y (fun x => subst (F x) P.rows) hb ?_) (mul_le_mul_of_nonneg_right hc hb)
    intro x
    have t := AbsoluteComposition.move p hs.le (locate ∘ tail) hs.le {locate x}
      (resize (Path.ratio l)) (F x) P.rows sh (fun i => (linear i).trans room.le)
    rw [Set.image_singleton] at t
    exact t.trans (paid x)
  · intro F b hb paid y
    rw [Pi.sub_apply,byParent l Q hq,byParent l P hp,← map_sub,← sum_sub_distrib]
    have q : 0 ≤ ε/(1-a) := div_nonneg ep (sub_pos.mpr room).le
    rw [mul_assoc]
    refine le_trans (payCell l hs y (fun x => subst (F x) Q.rows - subst (F x) P.rows) (mul_nonneg q hb) ?_)
      (mul_le_mul_of_nonneg_right hc (mul_nonneg q hb))
    intro x
    have t := AbsoluteComposition.vary p hs.le (locate ∘ tail) hs.le {locate x}
      (resize (Path.ratio l)) (F x) Q.rows P.rows sh room ep linear actual near
    rw [Set.image_singleton] at t
    have sym (W : Weight (Letter M →₀ ℕ)) (X Y : Series (Letter M)) :
        cost W (X-Y) = cost W (Y-X) := by
      rw [← neg_sub,← neg_one_smul ℝ,scaleCost,abs_neg,abs_one,one_mul]
    rw [sym,mul_comm]
    exact t.trans (mul_le_mul_of_nonneg_right (paid x) q)


end
end YMCS.AnalyticHistory
