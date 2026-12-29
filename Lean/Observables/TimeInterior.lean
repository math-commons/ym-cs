import TimeResponse

/-!
# Different lengths for the fixed insertion region and the reflected exterior
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

theorem inside [l.NeBot] (a : Fine A l) (w : movingLimit A l B f)
    (v : movingLimit A l D g) (d : Smooth f) (p : 0 < u)
    (h : tracks A l N u) (e : ∀ i, TwoStep (B i) (Y i))
    (z : ℝ) (o : 0 ≤ z)
    (s : ∀ᶠ i in l, ∃ n b, Reflected (anchored B N i)
      (fun n => anchored B N i (N i+n)*D i n) n b ∧ b ≤ z^2) :
    All A l D g := by
  have y := anchor_limit a w p h
  have m := later_limit y p h
  have k := d.relative u
  have r : ∀ᶠ i in l, ∃ X, Units (anchored B N i) X :=
    (many a.2 h p 2).mono fun i j => unit_powers (e i) j
  have j := complete a (r.mono fun i b => b.choose_spec.later (N i)) m (k.later p)
  have t : All A l (fun i n => anchored B N i (N i+n)*D i n)
      (fun t => relative f u (u+t)*g t) := by
    apply reflected_all a y (fun t q M l => (m t q M l).mul (v t q M l)) k z o
    filter_upwards [r,s] with i q b
    obtain ⟨t,c,e⟩ := b
    exact ⟨q.choose,t,c,q.choose_spec,e⟩
  intro n
  have i := (j n).inv a (fun _ _ => (exp_pos _).ne') (fun _ _ => (exp_pos _).ne')
  apply ((t n).mul i a).replace
  · intro x m
    rw [anchored,mul_right_comm,mul_inv_cancel₀ (exp_pos _).ne',one_mul]
  intro x _
  rw [relative,mul_right_comm,mul_inv_cancel₀ (exp_pos _).ne',one_mul]

#print axioms inside

end YMCS.Marked.Stress.Time
