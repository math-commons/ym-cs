import NewtonBox
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

lemma bandIndex.pos (h : bandIndex R X F n) (r : 0 < R) (a : 0 < F) : 0 < n :=
  Nat.cast_pos.mp ((mul_pos r a).trans_le h.1)

lemma Extension.turn (e : Extension U R c X Y L) (z : BalancedTrace U) (a : 0 < R) :
    Extension U R c Y L X := by
  obtain ⟨E,b,p,h⟩ := e
  refine ⟨fun F G x y t => E F G t x y,b,p,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),z.2.1] with F q u s n G m x y r j t d
  change |exp (U F n x y t)-E F G t x y| ≤ _
  rw [s n x y t (r.pos a u) (j.pos a u) (d.pos a u)]
  exact q n G m _ _ d r y j

lemma Extension.cube (e : Extension U R c L L L) (z : BalancedTrace U)
    (a : 0 < R) (l : 2*R ≤ L) :
    Extension U R c (L+R/32) (L+R/32) (L+R/32) := by
  have p : 0 < L := by linarith
  have q : 0 < L+R/32 := by positivity
  have x := (e.enlarge z a p p l).turn z a
  have y := (x.enlarge z a p q l).turn z a
  exact y.enlarge z a q q l

lemma Extension.iterate (a : 0 < R) (v : 0 < c) (z : BalancedTrace U) (n : ℕ) :
    let B := 2*R+n*(R/32)
    Extension U R c B B B := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨fun _ G => G,c,v,Eventually.of_forall (fun _ _ _ h => h)⟩
  | succ n ih =>
    have b : 2*R ≤ 2*R+n*(R/32) := le_add_of_nonneg_right (by positivity)
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc] using
      Extension.cube ih z a b

end
end YMCS.Torus.ShortTrace
