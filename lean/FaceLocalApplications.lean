import FaceLocalAtlas
import PositiveFace

/-! # Independently trivialized angular coordinates in the exterior and interior Stokes formulas -/
namespace KT3
open ANNS.ChapterIII.ComplexGeometry HolBundle
open Filter Topology MeasureTheory TopologicalSpace Set
open SerreTube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 7200

namespace SerreTube

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {A : Atlas Y} {d : ℕ} {b : A.Pure d} (g : Fundamental.Metric b)
    {Ω : Set X} {P : Normal.Patch Y d} {t : ℝ}
    (F : Exterior Ω (2*d)) (Γ : Y × ℝ → X)
    (j : Y → ℝ → F.C.Index) (T : ∀ x l, Normal.Trace P F.E t x l)

/-- The interior of the half-space chart points toward increasing radius
when the tube has been removed. Hence the minus on the angular vector. -/
def FaceData.ofLocal
    (D : let _ := borel Y
         let _ : BorelSpace Y := ⟨rfl⟩
         Face.LocalAtlas g F.C Γ .outside t
      (fun p => j p.1 p.2)
      (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h) F.D) :
    FaceData g Ω P t F j (fun x l => F.C.chart (j x l) (Γ (x,l))) T := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have H := Face.LocalAtlas.cover D
  simp only [Face.orient_outside] at H
  exact H

end SerreTube

namespace LaurentFamily

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b : ℕ → H} {z : ℂ} (S : FixedTube H b) (P : PolarModel z) {t : ℝ}

/-- The positive boundary orientation follows from the same half-space
rule on the opposite side of the level. -/
def PositiveFace.ofLocal [CompactSpace S.F.M] [BorelSpace P.X]
    {A : Atlas P.X} {a : A.Pure P.dim} (g : Fundamental.Metric a)
    (hμ : P.μ = HodgeVolume.dV g) (Γ : P.X × ℝ → S.F.M)
    (e : S.F.n = 2*P.dim) (j : P.X → ℝ → S.F.C.Index)
    (T : ∀ x l, Normal.Trace P.P S.F.E t x l)
    (D : Face.LocalAtlas g S.F.C Γ .inside t
      (fun p => j p.1 p.2)
      (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h ∘
        finCongr (congrArg Nat.succ e)) S.F.D) :
    PositiveFace S P t := by
  refine ⟨inferInstance,e,j,(fun x l => S.F.C.chart (j x l) (Γ (x,l))),T,?_⟩
  rw [hμ]
  have h := D.cover
  simp only [Face.orient_inside] at h
  exact h

end LaurentFamily
end
end KT3

#print axioms KT3.SerreTube.FaceData.ofLocal
#print axioms KT3.LaurentFamily.PositiveFace.ofLocal
