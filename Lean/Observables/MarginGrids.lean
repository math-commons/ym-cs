import MarginShape

/-!
# Initial data in regular boxes with quantitative separation suffice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.Unpaired
open Shell.LocalPhase hiding pitch
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

variable {δ r u v t ρ : ℝ}

variable {c : ℝ}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile


lemma NearCubes.of_small (v : SmallGrids l k) : NearCubes l k := by
  intro n r P
  obtain ⟨b,q,z⟩ := v n r P
  exact ⟨b,q,fun M g F p y A h _ => z M g F p y A h⟩

theorem regular_box (a : 1 < l.val) (o : Odd l.val) (d : 1 < m.val)
    (r : Nat.Coprime l.val m.val) (v : NearCubes l k) (w : NearCubes m k)
    (t : 2 ≤ n) (P : Fin n → Label) :
    ∃ b, 0 < b ∧ ∀ c : ℝ, 0 < c → 2*c < b →
      ClearBox k P c (pitch n*c/4) (2*c) (2*c) (2*c) := by
  obtain ⟨b,p,y⟩ := v n t P
  obtain ⟨h,q,z⟩ := w n t P
  refine ⟨min b h,lt_min p q,?_⟩
  intro c f g X u i j x e s
  have m₀ (l : Axis) : X.1 l < 2*c := by fin_cases l <;> assumption
  have m₁ : Balanced X := ⟨c,f,fun i => ⟨j i,m₀ i⟩,i⟩
  refine compatible_value (v.control o a) u (by omega) a d r ?_ ?_
  · intro F U
    exact y.sampled a (zero_lt_one.trans_le U.1) u
      (fun i => (m₀ i).trans (lt_min_iff.mp g).1) m₁
  exact z.sampled d zero_lt_one u (fun i => (m₀ i).trans (lt_min_iff.mp g).2) m₁

theorem near_products (a : 1 < l.val) (o : Odd l.val) (d : 1 < m.val)
    (r : Nat.Coprime l.val m.val) (v : NearCubes l k) (w : NearCubes m k) :
    SeparatedProducts k := by
  intro n t P X h
  obtain ⟨b,p,z⟩ := regular_box a o d r v w t (backLabel ∘ (backLabel ∘ (backLabel ∘ P)))
  have q : Tendsto (fun c : ℝ => c) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have j : Tendsto (fun c : ℝ => pitch n*c/4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((q.const_mul (pitch n)).div_const 4)
  have e : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, c < X.1 i := by
    rw [eventually_all]
    exact fun i => q.eventually (gt_mem_nhds (h.1 i))
  obtain ⟨c,x,i,u,y⟩ := (e.and ((j.eventually (clear_eventually h)).and
    ((q.eventually (gt_mem_nhds (show 0 < b/2 by positivity))).and
      (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin)))).exists
  have f := pitch_pos n
  exact single_clear (v.control o a) (by omega) (z _ y (by linarith))
    (by positivity) (by linarith) (by nlinarith only [mul_pos f y]) (by positivity) h i x

theorem near_construction {g R : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R)
    (a : 1 < l.val) (o : Odd l.val) (d : 1 < m.val) (r : Nat.Coprime l.val m.val) :
    FixedTorusLimit g k R ↔ NearCubes l k.natAbs ∧ NearCubes m k.natAbs := by
  constructor
  · intro h
    obtain ⟨f,m⟩ := (compatible_construction k p q a o d r).mp h
    exact ⟨NearCubes.of_small f,NearCubes.of_small m⟩
  exact fun h => (Orbit.centered_criterion k p q).mpr (near_products a o d r h.1 h.2)

#print axioms NearCubes.of_small
#print axioms regular_box
#print axioms near_products
#print axioms near_construction

end YMCS.Marked.XJ.Match.Compatible
