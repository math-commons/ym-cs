import LoopTimeGrid
/-!
# A discrete margin for all sufficiently fine representatives of a strictly positive date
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}

lemma At.margin (d : G.Grows f) (a : G.At f z t) (b : 0 < t) (s : G.At f r 0) :
    ∀ᶠ j in f, ∀ k : ℤ, |k| ≤ r j →
      0 ≤ z j+k ∧ z j+k+(z j+k) < ((G.box j 2).val:ℤ) := by
  have u := a.sub s
  rw [sub_zero] at u
  have v := (a.add s).add (a.add s)
  rw [add_zero] at v
  filter_upwards [d.pos,Tendsto.eventually_const_lt b u,
    (Tendsto.eventually_lt_const (lt_add_one (t+t)) v),
    d.long.eventually (eventually_gt_atTop (t+t+1))] with j h x y₁ y₂ k hk
  have y := lt_trans y₁ y₂
  change 0 < G.mesh j * ((z j - r j:ℤ):ℝ) at x
  change G.mesh j * ((z j + r j + (z j+r j):ℤ):ℝ) < G.mesh j * ((G.box j 2).val:ℝ) at y
  have p : 0 < z j - r j := by exact_mod_cast pos_of_mul_pos_right x h.le
  have q : z j + r j + (z j+r j) < ((G.box j 2).val:ℤ) := by
    exact_mod_cast (mul_lt_mul_iff_right₀ h).mp y
  rw [abs_le] at hk
  omega

lemma At.radii (d : G.Grows f) (a : G.At f z 0) (n : ℕ) :
    G.At f (fun j => (n:ℤ) * |z j|) 0 := by
  have e := (Tendsto.abs a).const_mul (n:ℝ)
  simp only [abs_zero,mul_zero] at e
  apply e.congr'
  filter_upwards [d.pos] with j h
  simp only [abs_mul,abs_of_pos h,Int.cast_mul,Int.cast_natCast,Int.cast_abs]
  ring

def Forward (G : Grid I) (f : Filter I) (p : I → ℝ → ℤ) (w : Tape ℝ) : Prop :=
  ∀ x ∈ w, ∃ t : ℝ, 0 < t ∧ G.At f (fun j => p j x.1) t

lemma Forward.room (d : G.Grows f) (a : G.Forward f p w) (s : G.At f r 0) :
    ∀ᶠ j in f, Room (G.box j) (retime (p j) w) (r j) := by
  induction w with
  | nil =>
    exact Eventually.of_forall (fun _ _ _ _ g => by cases g)
  | cons x w ih =>
    obtain ⟨t,h,b⟩ := a x List.mem_cons_self
    have q : G.Forward f p w := fun y hy => a y (List.mem_cons_of_mem _ hy)
    filter_upwards [ih q,b.margin d h s] with j u v k hk y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact v k hk
    exact u k hk y m

theorem motion (d : G.Grows f) (l : ℕ) (a : G.Forward f p u) (b : G.Forward f q v)
    (s : G.At f z 0) :
    Tendsto (fun j => pair (G.beta j) l (G.loops j) (retime (p j) u)
      (move (z j) (retime (q j) v)) -
        pair (G.beta j) l (G.loops j) (retime (p j) u) (retime (q j) v)) f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  have jn : 0 < (n:ℝ) := (by positivity : 0 < 2/ε).trans hn
  have x : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast jn.ne')
  have y := (div_lt_iff₀ e).mp hn
  have t := s.radii d n
  filter_upwards [d.even,d.thermal,a.room d t,b.room d t] with j i m r₁ r₂
  rw [dist_zero_right]
  exact (mul_lt_mul_iff_right₀ jn).mp
    ((jitter l (G.loops j) i m r₁ r₂ x le_rfl).trans_lt y)

end Grid

#print axioms Grid.At.margin
#print axioms Grid.At.radii
#print axioms Grid.Forward.room
#print axioms Grid.motion

end YMCS.Torus.WilsonLoop.Time
