import RealLedger
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
variable {G : Field M → Triple} {I : Field (fine l M)}

/-- One integration on real representatives. P and Q are classical
actions in their own grid units. No estimate on an inherited
absolute series of the three-law difference appears here. -/
structure Bridge (J : Laws (fine l M)) (D : Window l M)
    (P : Field (fine l M) → ℝ) (Q : Field M → ℝ)
    (τ t B K H : ℝ) where
  r : ℝ
  δ : ℝ
  C : ℝ
  R : ℕ
  w : ℕ → ℝ
  G : Field M → Triple
  high : Additions G r B C R w
  center : Field M → Field (fine l M)
  one : center 1 = 1
  tp : 0 < t
  volume : 0 < δ
  region : Set (Field M)
  base : (1:Field M) ∈ region
  small : ∀ V ∈ region, Small r V
  physical : ∀ V ∈ region, Measured J D P τ t δ V (center V) (G V)
  decreasing : ∀ V ∈ region, P (center V) ≤ Q V
  controls : ∀ V ∈ region, 4*C*energy V ≤ K*Q V
  rem : 4*count M*(w R*r^2) ≤ H
  frames : ∀ g V, rotate g V ∈ region → Q (rotate g V) = Q V

theorem in_region {l : ℕ+} {Q : Set (Field M)} {P : Window.Sweep l M} {s : ℝ}
    (a : Window.Chart Q δ P) (hs : 0 ≤ s)
    (J : Laws (Cells.fine l M)) (V : Field M) (u : (J.out a.window.cut hs).a V ≠ 0) :
    ∃ g, rotate g V ∈ Q := by
  by_contra! z
  apply u
  change a.window.cut.applyK s J.a V = 0
  unfold Cut.applyK
  suffices ∀ U, a.window.cut.accept U V = 0 by simp [Cut.K,this]
  intro U
  simp only [Window.cut,Set.indicator]
  split
  next v =>
    obtain ⟨g,_,⟨⟨V₀,X⟩,⟨m,_⟩,rfl⟩,e⟩ := (Window.orbit_iff _).mp v
    have b : rotate g V₀ = V := congrArg Prod.snd e
    have t : rotate g⁻¹ V = V₀ := by
      rw [← b]
      funext i
      simp [rotate,mul_assoc]
    exact (z g⁻¹ (t.symm ▸ m)).elim
  · rfl

namespace Bridge
variable (e : Bridge J D P Q τ t B K H)

lemma start : Measured J D P τ t e.δ 1 1 (e.G 1) := by
  have m := e.physical 1 e.base
  rw [e.one] at m
  exact m

theorem price (m : V ∈ e.region) :
    |B*((e.G V).diff-(e.G 1).diff)| ≤ (K*Q V+H)/2 := by
  refine (e.high.change (e.small _ m)).trans ?_
  linarith only [e.controls V m,e.rem]

theorem step (hs : 0 ≤ heat τ t) (x : J.Regular) (y : J.good)
    (b : 0 < B) (s : 2*B ≤ F) (k : 0 ≤ K) (a : Ledger J P F K H)
    (m : V ∈ e.region) :
    (J.out D.cut hs).live V ∧
    |B*((J.out D.cut hs).loss V-(J.out D.cut hs).loss 1)| ≤ K*Q V+H := by
  have z := (e.physical _ m).actual e.tp e.volume hs x y
  have u := e.start.actual e.tp e.volume hs x y
  have v := ledger_step b s k (e.decreasing _ m) (a _ (e.physical _ m).live)
  refine ⟨z.1,?_⟩
  rw [z.2,u.2,add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans ((add_le_add v (e.price m)).trans_eq (by ring))

theorem next (hs : 0 ≤ heat τ t) (x : J.Regular) (y : J.good)
    (b : 0 < B) (s : 2*B ≤ F) (k : 0 ≤ K) (a : Ledger J P F K H)
    (support : ∀ V, (J.out D.cut hs).a V ≠ 0 → ∃ g, rotate g V ∈ e.region) :
    Ledger (J.out D.cut hs) Q B K H := by
  intro V h
  obtain ⟨g,m⟩ := support V h.1
  have j := (e.step hs x y b s k a m).2
  rw [Fold.rotate_loss (x.step D hs),e.frames g V m] at j
  exact j

end Bridge

end
end YMCS.Torus.Vacuum.Forest
