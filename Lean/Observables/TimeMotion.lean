import TimeMobile

/-!
# Spatial periods, time and insertion points can move in every time derivative
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}

def Admissible (X Y T : ℝ) (P : Plan m) :=
  Clear P (cell T X Y) ∧ ∃ b : Period, ∀ j,
    0 < P.pos j 2 + b 2 ∧ P.pos j 2 + b 2 < T

def raw (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (P : Plan m) (X Y : ℝ) (w : Mesh 1) (n : ℕ) :=
  π₀ (Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim n (count X w) (count Y w)) (round P) w))

def probe (π₀ : ℂ →L[ℝ] ℝ) (l j : ℕ) (P : Plan m) (X Y T : ℝ) (w : Mesh 1) :=
  (-1:ℝ)^j * Stress.Time.step w.a (raw π₀ l P X Y w) j (count T w)

lemma mobile_limit {F G H₀ : Mesh 1 → ℝ} {f : Mesh 1 → Fin m → Period}
    (a : Admissible X Y T ⟨p₀,τ⟩) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (x : Tendsto F BoxControl.fine (𝓝 X)) (y : Tendsto G BoxControl.fine (𝓝 Y))
    (t : Tendsto H₀ BoxControl.fine (𝓝 T))
    (e : ∀ j k, Tendsto (fun w => f w j k) BoxControl.fine (𝓝 (τ j k))) (l j : ℕ) :
    Tendsto (fun w => probe π₀ l j ⟨p₀,f w⟩ (F w) (G w) (H₀ w) w) BoxControl.fine
      (𝓝 (iteratedDeriv j (curve π₀ l X Y ⟨p₀,τ⟩) T)) := by
  obtain ⟨c,b,d⟩ := a
  let A := beam F (show 0 < X from c.1 0) x
  let B := beam G (show 0 < Y from c.1 1) y
  have u := translated (A:=A) (B:=B) (T:=T) l c (b:=b) d (moving_tracks e) p j
  have v := (u.2 _ (mobile t (show 0 < T from c.1 2))).const_mul ((-1:ℝ)^j)
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at v
  exact v

theorem continuous_orders [φ.IsCountablyGenerated]
    (a : Admissible X Y T ⟨p₀,τ⟩) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (h : ∀ᶠ i in φ, Admissible (U₁ i) (V₁ i) (T₁ i) ⟨p₀,ξ i⟩)
    (x : Tendsto U₁ φ (𝓝 X)) (y : Tendsto V₁ φ (𝓝 Y)) (t : Tendsto T₁ φ (𝓝 T))
    (e : ∀ j k, Tendsto (fun i => ξ i j k) φ (𝓝 (τ j k))) (l j : ℕ) :
    Tendsto (fun i => iteratedDeriv j (curve π₀ l (U₁ i) (V₁ i) ⟨p₀,ξ i⟩) (T₁ i))
      φ (𝓝 (iteratedDeriv j (curve π₀ l X Y ⟨p₀,τ⟩) T)) := by
  apply diagonal (v:=fun i => probe π₀ l j ⟨p₀,ξ i⟩ (U₁ i) (V₁ i) (T₁ i))
  · filter_upwards [h] with i b
    exact mobile_limit (f:=fun _ => ξ i) b p tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds (fun _ _ => tendsto_const_nhds) l j
  intro k g
  exact mobile_limit (f:=ξ ∘ k) a p (x.comp g) (y.comp g) (t.comp g)
    (fun u v => (e u v).comp g) l j

#print axioms mobile_limit
#print axioms continuous_orders

end YMCS.Marked.InfiniteBox.Cylinder.Motion
