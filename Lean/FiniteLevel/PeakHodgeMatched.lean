import PeakHodgeResidual
/-!
# A finite instability theorem using only one local force and positive compression
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

def forceRadius (R : ℝ) (N : ℕ) := max 123 (2*geo R N + 16)

theorem matched_instability (hk : 0 ≤ K) (hb : 0 ≤ b) (hc : 0 < c)
    (hm : 0 ≤ m) (hg : 0 ≤ G) :
    ∃ (R : ℝ) (N : ℕ) (t₀ h₀ : ℝ), 0 < R ∧ 0 < N ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < h₀ ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ h, 0 < h → h ≤ t^3 → h ≤ h₀ →
    ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis),
      Wide M h (max 1 R) → Cap U h → LinkCap U h b → Attains U h o i →
      ∀ (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M))
        (paths : Axis → List (Tap Axis)),
      Matched P paths K → PositiveExact P h c →
      Quad (radius h o) h R (4*geo R N) G (dual U h) →
      Force U h (liftKernel paths U (dual U h)) (radius h o) (forceRadius R N) t →
      ∃ n, Width U h t n ∧ Negative U h t m (probe o h R N (trial U h n)) := by
  have kw : 0 ≤ 1+2*K := by positivity
  have kr : 0 ≤ 6+10*(1+2*K) := by positivity
  obtain ⟨R,N,t₀,h₀,rp,np,tp,ts,hp,main⟩ :=
    elliptic_instability (ellipticCost_pos hc kw) kr (linearCost_pos hb K) hb hg hm hk kw
  refine ⟨R,N,t₀,h₀,rp,np,tp,ts,hp,?_⟩
  intro t ht ht₀ h hh low z M U o i wide u link peak P paths p pos g a
  have small := ht₀.trans ts
  have hs := low.trans (pow_le_one₀ ht.le small (n:=3))
  have rows := p.coefficients hh
  have residual := p.linear_force link hh hb u hs a small
  obtain ⟨n,w,k⟩ := main t ht ht₀ h hh low z M U o i wide u link peak Channels
    (frozen P) (rows.elliptic hh pos hc kw) (rows.frozen_rows hh kw)
    (fun j x hx => residual j x (hx.trans (le_max_left _ _))) g
  refine ⟨n,w,k _ (p.spread U _) (p.bound U (u.dual_le hh)) ?_⟩
  intro j k x hx
  exact a j k x (le_max_of_le_right (by linarith only [hx,small]))

#print axioms matched_instability

end YMCS.Peak.Lattice
