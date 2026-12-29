import PeakClearMesh
/-!
# Failure of localized descent implies a large covariant force
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

theorem descent_or_force (hk : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) (hq : 0 < q) :
    ∃ L B C t : ℝ, 1 ≤ L ∧ b+2 ≤ B ∧ 5 ≤ C ∧ 0 < t ∧ t ≤ 1 ∧
    ∀ J : ℝ, ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis)
      (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (paths : Axis → List (Tap Axis))
      (A₀ : Field M → ℝ),
      Wide M h L → Cap U h → LinkCap U h b → Attains U h o i →
      SymmetricForm P h → Matched P paths K → PositiveExact P h c →
      Model P o h L B C J q U A₀ → Holds o h L B C U A₀ →
      ¬ Force U h (liftKernel paths U (dual U h)) (radius h o) L t := by
  obtain ⟨R,N,t,hr,_,ht,ts,des⟩ := peak_drop hk hb.le hc (growthCost_pos K b q)
  have gp := geo_pos hr N
  have lp : 0 ≤ trialCost R t := by unfold trialCost; positivity
  let L := rangeCost R N
  have l₁ : max 1 R ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have l₂ : forceRadius R N ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have l₃ : 17*(4*geo R N) ≤ L := le_max_right _ _
  have l₄ : 2*geo R N ≤ L := by linarith only [l₃,gp]
  refine ⟨L,edgeCost b,faceCost b R t,t,(le_max_left _ _).trans l₁,le_max_right _ _,
    le_max_of_le_right (by linarith only [lp]),ht,ts,?_⟩
  intro J
  obtain ⟨d,h₁,hd,hp,hu,work⟩ := des J
  obtain ⟨h₀,hz,sm,good⟩ := fine_exists hr hd hp (4*geo R N) J b
  refine ⟨h₀,hz,sm.trans hu,?_⟩
  intro h hh low M U o i P paths A₀ wide cap link peak sy p pos law stable force
  have fine := good h hh low
  have hs := low.trans sm
  have fs := hs.trans hu
  have e := law.restrict hh le_rfl (le_max_left _ _) (le_max_left _ _)
  have small := stable.restrict hh le_rfl (le_max_left _ _) (le_max_left _ _)
  have quad := growth hk hb hq hh fs fine.link fine.fee cap link p sy e.floor₀ small
    e.at₀ e.atU fine.start l₃ fine.last
  have close := law.restrict hh l₄ (le_max_right _ _) (le_max_right _ _)
  obtain ⟨W,edit,drop⟩ := work h hh hs M U o i P paths A₀ (fun j => l₁.trans (wide j))
    cap link peak sy p pos quad (fun j k x hx => force j k x (hx.trans l₂)) close.atU
  exact stable.excludes hh fs fine.low
    (edit.relax hh l₄ (le_max_right _ _) (le_max_right _ _)) drop

#print axioms descent_or_force

end YMCS.Peak.Lattice
