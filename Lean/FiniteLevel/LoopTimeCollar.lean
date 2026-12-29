import LoopTimeAnchored
/-!
# A one-sided estimate for splitting equal-time groups
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {d h t : ℤ} {v w : Tape ℤ}

lemma forward_mid (a : EvenBox N) (b : 1 ≤ β)
    (p : ∀ r : ℤ, 0 ≤ r → r ≤ d → Front N (move r w))
    (u : 0 ≤ t) (m : 0 ≤ h) (k : t+h+h ≤ d+d) :
    2 * echo β l C w (t+h) ≤ echo β l C w t + echo β l C w (t+h+h) := by
  let n := t/2
  let W := ![move n w,move (n+h) w]
  have s (i : Fin 2) : Front N (W i) := by
    fin_cases i
    · exact p n (by dsimp [n]; omega) (by dsimp [n]; omega)
    · exact p (n+h) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have z := midpoint (even_odd_form l C a b W s (d:=t%2) (by omega))
  change 2 * (pair β l C (move n w) (move (t%2) (move (n+h) w))).re ≤
    (pair β l C (move n w) (move (t%2) (move n w))).re +
    (pair β l C (move (n+h) w) (move (t%2) (move (n+h) w))).re at z
  simp only [offset] at z
  rw [show n+(n+h)+t%2 = t+h by dsimp [n]; omega,
    show n+n+t%2 = t by dsimp [n]; omega,
    show n+h+(n+h)+t%2 = t+h+h by dsimp [n]; omega] at z
  exact z

lemma forward_max (a : EvenBox N) (b : 1 ≤ β)
    (p : ∀ r : ℤ, 0 ≤ r → r ≤ d → Front N (move r w))
    (m : 0 ≤ t) (k : t ≤ d) :
    echo β l C w t ≤ max (echo β l C w 0) (echo β l C w d) := by
  let F := fun n : ℕ => echo β l C w n
  have r (n : ℕ) (q : n+2 ≤ d.toNat) : 2 * F (n+1) ≤ F n + F (n+2) := by
    have u := forward_mid l C a b p (t:=n) (h:=1) (by omega) (by decide) (by omega)
    simpa only [F,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using u
  have s := midpoint_maximum F (le_max_left (F 0) (F d.toNat)) (le_max_right _ _) r
    t.toNat (by omega)
  simpa only [F,Int.toNat_of_nonneg m,Int.toNat_of_nonneg (m.trans k),Nat.cast_zero] using s

theorem collar (a : EvenBox N) (b : 1 ≤ β) (q : Front N v)
    (p : ∀ r : ℤ, 0 ≤ r → r ≤ d → Front N (move r w))
    (m : 0 ≤ h) (k : h+h ≤ d) :
    ‖pair β l C v (move h w) - pair β l C v w‖^2 ≤
      echo β l C w 0 + max (echo β l C w 0) (echo β l C w d) -
        4 * echo β l C w d + 2 * echo β l C w (d+d-h) := by
  have c : Front N w := by simpa only [move_zero] using p 0 le_rfl (by omega)
  have e := shift_variance l C a b h q c (p h m (by omega))
  have u := forward_max l C a b p (add_nonneg m m) k
  have z := forward_mid l C a b p m (h:=d-h) (by omega) (by omega)
  rw [show h+(d-h)+(d-h) = d+d-h by omega,show h+(d-h) = d by omega] at z
  linarith only [u,e,z]

#print axioms forward_mid
#print axioms forward_max
#print axioms collar

end YMCS.Torus.WilsonLoop.Time
