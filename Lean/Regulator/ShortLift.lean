import ShortWilson
import FixedGrid
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

def Settles (G : Filter ι) (v : ι → ℝ) := ∃ y, Tendsto v G (𝓝 y)

lemma Settles.change {u v : ι → ℝ} (h : Settles G u)
    (q : ∀ᶠ i in G, u i = v i) : Settles G v := by
  obtain ⟨y,a⟩ := h
  exact ⟨y,a.congr' q⟩

lemma Settles.sub {u v : ι → ℝ} (h : Settles G u)
    (q : Settles G v) : Settles G (fun i => u i - v i) := by
  obtain ⟨y,a⟩ := h
  obtain ⟨t,b⟩ := q
  exact ⟨y-t,a.sub b⟩

lemma lift_short (h : ∀ j, q ≤ j → j ≤ q+2*k → Settles G (fun i => z i j)) :
    Settles G (fun i => truncate (z i) q k) := by
  classical
  have d : ∀ j, ∃ y, q ≤ j → j ≤ q+2*k → Tendsto (fun i => z i j) G (𝓝 y) := by
    intro j
    by_cases u : q ≤ j ∧ j ≤ q+2*k
    · obtain ⟨y,e⟩ := h j u.1 u.2
      exact ⟨y,fun _ _ => e⟩
    exact ⟨0,fun a b => (u ⟨a,b⟩).elim⟩
  choose t p using d
  exact ⟨truncate t q k,truncate_tendsto p⟩

theorem lower [G.NeBot] {u x v : ι → ℝ}
    (hx : ∀ᶠ i in G, x i ^ 2 ≤ u i * v i)
    (q : Settles G u) (w : Settles G (fun i => log (x i)))
    (xp : ∀ᶠ i in G, 0 < x i) (v₀ : Settles G v) :
    Settles G (fun i => log (v i)) := by
  obtain ⟨a,ha⟩ := q
  obtain ⟨b,hb⟩ := w
  obtain ⟨c,hc⟩ := v₀
  have s : Tendsto x G (𝓝 (exp b)) := hb.rexp.congr' (xp.mono (fun _ t => exp_log t))
  have g := le_of_tendsto_of_tendsto (s.pow 2) (ha.mul hc) hx
  have e : c ≠ 0 := by intro he; rw [he,mul_zero] at g; exact (by positivity : 0 < exp b ^ 2).not_ge g
  exact ⟨_,hc.log e⟩

end
end YMCS.Torus.ShortTrace
