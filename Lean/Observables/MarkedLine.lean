import MarkedAnchor

/-!
# A bounded short reading gives the full continuum of marked time ratios
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

def markAt (l : ℕ) (G : α → Mesh 1) (W : α → Torus.Bridge.Chart.Input → ℂ)
    (T X Y : α → ℕ) (i : α) :=
  paid (beta 1 (G i).a) l (W i) (X i) (Y i) (T i)

lemma mark_eq (w : Mesh 1) (l t x y : ℕ) (f : Torus.Bridge.Chart.Input → ℂ) :
    paid (beta 1 w.a) l f x y t = exp (adjust l w t x y) *
      Dominance.reads (beta 1 w.a) l f x y t := by
  rw [Dominance.paid,Dominance.reads,adjust,← mul_assoc,← exp_add,sub_add_cancel]

lemma ApproxTable.error (a : ApproxTable φ G l W L X Y c₀)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space φ L U T) (x : Fits φ L U X) (y : Fits φ L U Y)
    (b : ∀ᶠ i in φ, Anchor G l W L X Y i 0 ≤ C) :
    Tendsto (fun i => Anchor G l W L X Y i (rest L T i) -
      sampleSum (c₀ i) (spectrum l (G i) (X i) (Y i)) (rest L T i)) φ (𝓝 0) := by
  have h := (tail_power w p t x y).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (a.mono fun i q => (q.2 _).1) ?_
  filter_upwards [a,b,valid_late w p t.1] with i r s e
  exact (r.2 _).2.trans (mul_le_mul_of_nonneg_right s (pow_nonneg
    (div_nonneg ((bare_valid _ _ _ e.1).1 _) (bare_valid _ _ _ e.1).top.le) _))

theorem Tracks.mark (g : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Space (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (a : Small (↑V) W L)
    (b : ∀ᶠ i in (V:Filter α), Anchor G l W L X Y i 0 ≤ C) :
    ∃ c : Fin d → ℝ, (∀ j, c j ∈ Set.Icc (0:ℝ) C) ∧
      ∀ T' z, Space (↑V) L U T' → Ratio (↑V) T T' z →
        Tendsto (markAt l G W T' X Y) (↑V) (𝓝 (Crossover.weighted A c z)) := by
  obtain ⟨c,u⟩ := get_chart w p a X Y
  obtain ⟨e,r,h⟩ := u.limit b
  refine ⟨e,r,?_⟩
  intro T' z s v
  have k := (u.error w p s x y b).add (g.weighted w p t s v h)
  have m := ((continuous_exp.tendsto _).comp (vanish w p s.1 x y).1).mul k
  rw [zero_add,exp_zero,one_mul] at m
  refine m.congr' ?_
  filter_upwards [s.1.above] with i f
  simp only [Function.comp_apply,sub_add_cancel,Anchor,rest,Nat.add_sub_of_le f,markAt,mark_eq]

#print axioms mark_eq
#print axioms ApproxTable.error
#print axioms Tracks.mark

end YMCS.Five.Exterior.Counts.Crossover
