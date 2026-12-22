import ANNS.ChapterIII.AdjunctionCech
import ANNS.ChapterII.FlatChernPower

/-! # A Čech transition rule for tensor products with a line power -/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open AnalyticGeometry.Adjunction HolBundle HolBundle.Line
open OrderedCech OrderedCech.Comparison Descent
open ANNS.ChapterII.SheafModules
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

theorem read_power {T : Opens X} (s : S A.units.obj T) (x : T) (k : ℕ) :
    readUnit (A:=A) (k • s) x = readUnit (A:=A) s x ^ k := by
  induction k with
  | zero => rw [zero_smul,pow_zero]; rfl
  | succ k ih =>
    rw [succ_nsmul,pow_succ,← ih]
    rfl

theorem power_rule (u : ι → X → ℂ)
    (hu : ∀ i,∀ x ∈ W i, A.Good (u i) x) (hn : ∀ i,∀ x ∈ W i,u i x ≠ 0)
    (L M N : HolBundle.Object A 1) (c : iSup W = ⊤)
    (r : ChangeIndex L W) (s : ChangeIndex M W) (t : ChangeIndex N W)
    (he : ∀ i j (x : X),x ∈ W i → x ∈ W j →
      u j x * factor L (r.index i) (r.index j) x =
        u i x * (factor M (s.index i) (s.index j) x *
          factor N (t.index i) (t.index j) x ^ n)) :
    Line.cl L = Line.cl M + n • Line.cl N := by
  apply (remark_3_104 _).injective
  rw [map_add,map_nsmul]
  change cechIso A (bundleClass L) = cechIso A (bundleClass M) + n • cechIso A (bundleClass N)
  rw [pulled_cech L r c,pulled_cech M s c,pulled_cech N t c,← map_nsmul,← map_add,
    ← ContinuousAtlas.cl_nsmul,← cl_add]
  refine congrArg _ (Eq.symm (gauge_compare u hu hn _ _ _ _ ?_))
  intro i j x
  change u j x.val * readUnit (A:=A) (pulled L r ![i,j]) x =
    u i x.val * (readUnit (A:=A) (pulled M s ![i,j]) x *
      readUnit (A:=A) (n • pulled N t ![i,j]) x)
  rw [read_power,pulled_value,pulled_value,pulled_value]
  exact he i j x.val (x.property 0) (x.property 1)

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.read_power
#print axioms KT3.CI.DP.Blow.power_rule
