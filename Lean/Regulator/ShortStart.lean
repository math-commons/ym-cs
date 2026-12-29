import ShortRecover
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

lemma Settles.scale {u : ι → ℝ} (h : Settles G u) (c : ℝ) :
    Settles G (fun i => c * (u i + 1)) := by
  obtain ⟨y,e⟩ := h
  exact ⟨_,(e.add_const 1).const_mul c⟩

lemma Settles.exponential {u : ι → ℝ} (h : Settles G u) :
    Settles G (fun i => exp (u i)) := by
  obtain ⟨y,e⟩ := h
  exact ⟨_,e.rexp⟩

lemma Settles.restore {u v : ι → ℝ} (h : Settles G (fun i => u i - v i)) (z : Settles G v) :
    Settles G u := by
  obtain ⟨a,f⟩ := h
  obtain ⟨b,g⟩ := z
  exact ⟨_,(f.add g).congr (fun _ => sub_add_cancel _ _)⟩

def SmallRead (G : Filter ι) (z : ι → ℕ → ℝ) (n : ℕ) :=
  ∀ j, 0 < j → j ≤ n → Settles G (fun i => z i j)

def AxisTrace (f : ℕ → ℝ) := ∀ w : ℝ, Moments (fun n => exp (f n - n*w))

/-- Center at the actual anchor plus one unit. The scaled anchor
has value exp(-1) even before taking the cutoff limit. -/
def atPower (u : ℕ) (f : ℕ → ℝ) (A : ℝ) (t : ℕ) := exp (f t - t*((A+1)/u))

lemma axis_scale {A : ι → ℝ} (w : Settles G A)
    (h : SmallRead G z n) (u : ℕ) (x : 0 < j) (y : j ≤ n) :
    Settles G (fun i => log (atPower u (z i) (A i) j)) := by
  simp only [atPower,log_exp]
  exact ((h j x y).sub (w.scale (j/u))).change
    (Eventually.of_forall (fun i => by ring))

lemma at_last {A : ι → ℝ} (u₀ : 0 < u) (a : ∀ᶠ i in G, z i u = A i) :
    ∀ᶠ i in G, atPower u (z i) (A i) u < 1 := by
  filter_upwards [a] with i e
  rw [atPower,e,mul_div_cancel₀ _ (by positivity : (u:ℝ) ≠ 0),exp_lt_one_iff]
  linarith

end
end YMCS.Torus.ShortTrace
