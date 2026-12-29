import ShortStart
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

variable {A Y : ι → ℝ} {l r : ℕ}

def Band (l r u : ℕ) (G : Filter ι) (z : ι → ℕ → ℝ) (A Y : ι → ℝ) :=
  (∀ᶠ i in G, AxisTrace (z i)) ∧
  SmallRead G z ((l-r)*u) ∧
  (∀ᶠ i in G, z i u = A i) ∧
  (∀ᶠ i in G, z i (l*u) = Y i)

lemma Band.near (h : Band l r u G z A Y) (u₀ : 0 < u) (a : 8*r < l)
    (s : Settles G A) :
    ReadsTo G (fun i => exp (Y i - l*(A i+1))) (r*u) := by
  let q := (l-3*r)*u
  have x : u+2*(r*u) ≤ q := by
    rw [← mul_assoc]
    simpa [q,add_mul] using Nat.mul_le_mul_right u (show 1+2*r ≤ l-3*r by omega)
  have e : q+3*(r*u) = l*u := by
    rw [← mul_assoc,show q = (l-3*r)*u from rfl,← add_mul]
    congr 1; omega
  have b : q+2*(r*u) = (l-r)*u := by
    rw [← mul_assoc,show q = (l-3*r)*u from rfl,← add_mul]
    congr 1; omega
  refine short (z := fun i => atPower u (z i) (A i))
    (h.1.mono (fun i w => w _)) u₀ (at_last u₀ h.2.2.1) x ?_ ?_
  · intro j g y
    have v := axis_scale s h.2.1 u (show 0 < j by omega) (y.trans_eq b)
    simpa only [atPower,log_exp] using v.exponential
  filter_upwards [h.2.2.2] with i f
  rw [e,atPower,f,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity : (u:ℝ) ≠ 0)]

lemma Band.anchor (h : Band l r u G z A Y) (u₀ : 0 < u) (a : 8*r < l) :
    Settles G A :=
  (h.2.1 u u₀ (Nat.le_mul_of_pos_left u (by omega))).change h.2.2.1

end
end YMCS.Torus.ShortTrace
