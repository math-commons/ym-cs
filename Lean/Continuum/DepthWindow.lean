import WindowHistory

/-! A contraction estimate for a difference of centered interactions.
Only the linear reference on one tested window is used. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} {P S : ∀ i, Map (M i) (M (i+1))}
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {x : ∀ i, Family (M i)}
    {K₀ L K C d : ℝ} {h : ℕ} {D E η : ℝ}

/-- Difference of centered gauge-invariant lists. The two domains need not coincide. -/
lemma stored_difference {H : Shape} {u v : Family H} {A B : Domain H}
    (a : Stored hs ρ D u) (b : Stored hs ρ E v)
    (i : Invariant A ρ u) (j : Invariant B ρ v) :
    Stored hs ρ (D+E) (u-v) := by
  have read (w : RealAngles H) (p : Scalar.fitsUnit w) (y : Site H) :
      Scalar.value ((u-v) y) w = Scalar.value (u y) w - Scalar.value (v y) w := by
    simp only [Pi.sub_apply,← Scalar.read w _ p,map_sub]
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [Pi.sub_apply,sub_eq_add_neg]
    apply (addCost _ _ _).trans
    rw [← neg_one_smul ℝ,scaleCost,abs_neg,abs_one,one_mul]
    exact add_le_add (a.1 y) (b.1 y)
  · intro y
    rw [read _ (fun _ => by simp),a.2.1,b.2.1,sub_zero]
  intro y c
  filter_upwards [local_pairs A ρ c,local_pairs B ρ c] with t e f
  change Scalar.value _ (angular ρ (rotate t.1 t.2)) = Scalar.value _ (angular ρ t.2)
  rw [read _ e.1,read _ e.2.1,i _ _ e,j _ _ f]

/-- A local estimate on the actual maps. The constant 3/4 includes both
the linear window contraction (1/2) and the allowed nonlinear drift (1/4).
The residual is tested against the stationary map of just one history. -/
theorem Window.depth_step (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (hn : n ≤ N) (mn : m ≤ n) (width : n-m = h)
    (test : Tested hs C d (pieceMap P m n mn))
    (nd : 0 ≤ D) (ne : 0 ≤ E)
    (old : ∀ i, m ≤ i → i < n → Stored hs ρ D (x i))
    (center : ∀ y, trim (x n y) = x n y)
    (res : ∀ i, m ≤ i → i < n → fits hs (x (i+1) - (S i).run (x i)) E) :
    fits hs (x n) (3/4*D + exposure A h * E) := by
  have t : m < n := by have := u.size; omega
  have a := u.propagation
  have g := u.drift
  have e (i : ℕ) (mi : m ≤ i) (j : i < n) :
      fits hs (x (i+1) - (P i).run (x i)) (E+A*ε*D) := by
    have z := fits_plus (res i mi j) ((c i (j.trans_le hn)).diff _ D nd (old i mi j).1)
    rwa [sub_add_sub_cancel] at z
  have l : fits hs (x n - (pieceMap P m n mn).run (x m))
      ((A+2)^(n-m)*(0+(E+A*ε*D))) := by
    suffices eq : ∀ (j : ℕ) (mj : m ≤ j) (j' : j ≤ n) (y : Family (M j)) (B : ℝ),
        0 ≤ B → fits hs (x j - y) B →
        fits hs (x n - (pieceMap P j n j').run y) ((A+2)^(n-j)*(B+(E+A*ε*D))) from
      eq m le_rfl mn (x m) 0 le_rfl (by rw [sub_self]; intro i; simp [zeroCost])
    intro j mj j'
    induction j' using Nat.decreasingInduction with
    | self =>
      intro y B _ v i
      rw [pieceMap,trivial_interval,Nat.sub_self,pow_zero,one_mul,Pi.sub_apply,
        same_arrow,← center i,← map_sub]
      exact (no_loss _ _).trans ((v i).trans (le_add_of_nonneg_right (by positivity)))
    | of_succ j jn ih =>
      intro y B b v
      have f := (c j (jn.trans_le hn)).map (x j-y) B b v
      rw [map_sub] at f
      have w := fits_plus (e j mj jn) f
      rw [sub_add_sub_cancel] at w
      have o := ih (by omega) ((P j).run y) _ (by positivity) w
      rw [pieceMap,longer _ jn,← Arrow.sequential]
      refine fits_weaken o ?_
      rw [show n-j = n-(j+1)+1 by omega,pow_succ,mul_assoc ((A+2)^(n-(j+1)))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have z : 0 ≤ E+A*ε*D := by positivity
      nlinarith only [z,b,mul_nonneg a z]
  obtain ⟨r,k,w⟩ := test.move u.cost hr (old m le_rfl t)
  have q : fits hs ((pieceMap P m n mn).run (x m)) (r*D) :=
    w D nd (old m le_rfl t).1
  have j := fits_plus l q
  rw [sub_add_cancel,width,zero_add] at j
  refine fits_weaken j ?_
  have b₁ := mul_le_mul_of_nonneg_right (k.trans u.shrink) nd
  have b₂ := mul_le_mul_of_nonneg_right u.small nd
  unfold exposure at b₂ ⊢
  linarith only [b₁,b₂]


/-- Iterate the tested window on a common terminal segment. N is the
number of shared steps. To use r windows, the single-step estimate
is required only on the last r*h steps. No bound on differences
between the two classical maps is charged outside that segment. -/
theorem Window.depth_tail (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (test : ∀ n ≤ N, ∀ m, ∀ mn : m ≤ n, n-m = h → Tested hs C d (pieceMap P m n mn))
    (nd : 0 ≤ D) (ne : 0 ≤ E) (no : 0 ≤ η)
    (slack : exposure A h * η ≤ 1/8)
    (base : ∀ i ≤ N, Stored hs ρ D (x i))
    {r : ℕ} (enough : r*h ≤ N)
    (res : ∀ i, N-r*h ≤ i → i < N → ∀ B, 0 ≤ B → fits hs (x i) B →
      fits hs (x (i+1) - (S i).run (x i)) (η*B+E)) :
    fits hs (x N) ((7/8:ℝ)^r * D + 8*exposure A h * E) := by
  have ae := exposure_one u.propagation h
  have nn : 0 ≤ exposure A h := zero_le_one.trans ae
  suffices w : ∀ j ≤ r, ∀ n ≤ N, N-r*h+j*h ≤ n →
      fits hs (x n) ((7/8:ℝ)^j * D + 8*exposure A h * E) from
    w r le_rfl N le_rfl (by omega)
  intro j
  induction j with
  | zero =>
    intro _ n hn _
    rw [pow_zero,one_mul]
    exact fits_weaken (base n hn).1 (le_add_of_nonneg_right (by positivity))
  | succ j ih =>
    intro jr n hn len
    rw [Nat.succ_mul] at len
    let B := (7/8:ℝ)^j * D + 8*exposure A h * E
    have b : 0 ≤ B := by unfold B; positivity
    have obs (i : ℕ) (z : n-h ≤ i) (f : i < n) : Stored hs ρ B (x i) :=
      ⟨ih (by omega) i (by omega) (by omega),(base i (by omega)).2⟩
    have width : n-(n-h) = h := by omega
    have g := u.depth_step (x := x) hr c hn (Nat.sub_le n h) width
      (test n hn _ _ width) b (show 0 ≤ η*B+E by positivity) obs
      (trim_stored (base n hn)) (fun i f w => res i (by omega) (by omega) _ b (obs i f w).1)
    refine fits_weaken g ?_
    rw [pow_succ]
    have z := mul_le_mul_of_nonneg_right slack b
    unfold B at z ⊢
    linarith only [z]

end
end YMCS.AnalyticHistory
