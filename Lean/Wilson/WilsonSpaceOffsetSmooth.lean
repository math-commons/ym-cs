import WilsonSpaceOffsetEntries
/-!
# Every moving-point extraction has the same projection onto the spatial test vectors
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}

variable {v : ∀ i, Plane.Base (N i)} {a₁ : Area}
    (j : Tendsto (fun i => chart _ (v i)) atTop (𝓝 a₁))
variable {d : ℕ → ℕ} (l : Tendsto d atTop atTop) {Y : ℕ → ℕ → ℝ → ℂ}
    (a' : Records (N ∘ d) (b ∘ d) k (offsetSites L p ∘ d)
      (fun i => offsetWeights N v (d i)) Y)

include u r m w z j l a'

theorem offset_probe (q n : ℕ) (s t : Date) :
    Y 0 (2*Nat.pair q n+1+1) ((s.val+t.val)/2) - 1 =
      ⟪probes u r (q,windows n,s),translation u r m (-a₁) (retained u r w z p t)⟫_ℂ := by
  have h := (u.tests p).prices.samples ((s.val+t.val)/2)
  have e : Tendsto (fun i => shifted (chart _ (v i)) (windows n)) atTop
      (𝓝 (shifted a₁ (windows n))) :=
    shifted_continuous.continuousAt.tendsto.comp (j.prodMk_nhds tendsto_const_nhds)
  have b₀ := anchor_limit u r w z p q s t e h
  rw [← translate u r m,LinearIsometryEquiv.inner_map_eq_flip,inverse_translation] at b₀
  refine tendsto_nhds_unique ((a' 0 _ _ (mean_date s t) _ (h.pull l)).sub_const 1)
    ((b₀.comp l).congr ?_)
  intro i
  exact ((offset_window (N:=N) (b:=b) (k:=k) (L:=L) (v:=v) p q n (d i) _).trans
    (half_move _ _ _ _ _ _)).symm

theorem offset_stock (n : ℕ) (s t : Date) :
    Y 0 (2*n+1+1) ((s.val+t.val)/2) - 1 =
      ⟪packet φ n s.val,translation u r m (-a₁) (retained u r w z p t)⟫_ℂ := by
  rw [shelf_packet u r n s,← offset_probe u r m w z j l a',Nat.pair_unpair]

#print axioms offset_probe
#print axioms offset_stock
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
