import BridgeFlat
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

/-- Common real coefficient and shape allowance on successive
integrations at the physical couplings. -/
inductive Tower (N : Shape) (β : ℝ) (k : ℤ) (K H d : ℝ) :
    {M : Shape} → Laws M → (Field M → ℝ) → ℝ → Prop where
  | start (b : 0 < β) (a : 1 ≤ d) : Tower N β k K H d (Laws.start N β k) energy β
  | step {M : Shape} {l : ℕ+} {F B τ t : ℝ} {J : Laws (fine l M)}
      {D : Window l M} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
      (old : Tower N β k K H d J P F) (a : Bridge J D P Q τ t B K H)
      (hs : 0 ≤ heat τ t) (b : 0 < B) (grow : 2*B ≤ F)
      (upper : Proper (J.out D.cut hs) Q d)
      (support : ∀ V, (J.out D.cut hs).a V ≠ 0 → ∃ g, rotate g V ∈ a.region)
      (pure : ∀ V, energy V = 0 → Q V ≤ 0)
      (frames : ∀ V : Field M, energy V = 0 → ∃ g, rotate g V ∈ a.region) :
      Tower N β k K H d (J.out D.cut hs) Q B

theorem Tower.estimates (u : Tower N β k K H d Y Q B) (v : 0 ≤ K) (h : 0 ≤ H) :
    Y.Regular ∧ Y.good ∧ Proper Y Q d ∧ Ledger Y Q B K H ∧ PhaseBound Y (H/4) B := by
  induction u with
  | start b a =>
    exact ⟨Laws.start_regular _ _ _,Laws.initial _ _ _,proper_start _ _ _ a,
      Ledger.start _ _ _ v h,phase_bare _ _ _ (by positivity) b⟩
  | step _ a hs b grow upper support pure frames ih =>
    obtain ⟨x,y,z,l,t⟩ := ih
    exact ⟨x.step _ hs,Laws.holds y _ hs,upper,a.next hs x y b grow v l support,
      (a.flat b z.1 pure frames).step hs a.tp a.volume x b (by positivity) grow t⟩

theorem Tower.real (u : Tower N β k K H d Y Q B) (v : 0 ≤ K) (h : 0 ≤ H) :
    Centered Y B (K*d) H ∧ PhaseBound Y (H/4) B := by
  obtain ⟨_,_,z,a,t⟩ := u.estimates v h
  exact ⟨a.centered v z.2,t⟩

end
end YMCS.Torus.Vacuum.Forest
