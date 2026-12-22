import DPResidualRank

/-! # Residual functions in affine coordinates at an arbitrary center -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

variable {X : Type} [TopologicalSpace X] [T1Space X] {A : Atlas X} {p : X}
    (c : Center A p r) (f : ProjectiveAtlas.Frame (H (r+1)) r)
    (B : H (r+1) → H (r+1) →L[ℂ] H m) {z : c.space}

def residual (x : c.space) : H m :=
  B (c.e (c.proj x)) (normalized (lead f) (c.direction x))

def pair (x : c.space) := (residual c f B x,exceptionalEq c f x)

theorem good_residual (hz : z ∈ (patch c f).source) (hp : c.proj z = p)
    (hb : AnalyticAt ℂ B 0) : c.atlas.Good (residual c f B) z := by
  have hl : c.atlas.Good (fun w => B (c.e (c.proj w))) z :=
    ((c.good (c.in_inner.mp hz.1)).comp (c.regular z)).postcomp
      (show AnalyticAt ℂ B (c.e (c.proj z)) by rwa [hp,c.zero])
  exact hl.clm_apply ((good_normalized (basis r) f (p := c.direction z) hz.2).comp
    (F := c.direction) (c.direction_regular hz.1))

def pack (x : H r × ℂ) := (Slice.blocks r 1).symm (x.1,fun _ => x.2)

theorem pack_good (x : H r × ℂ) : AnalyticAt ℂ pack x :=
  ((Slice.blocks r 1).symm.analyticAt _).comp (f := fun y : H r × ℂ => (y.1,fun _ => y.2))
    (analyticAt_fst.prod (analyticAt_pi_iff.mpr fun _ => analyticAt_snd))

theorem pack_center (hp : c.proj z = p) :
    pack (ratios f (c.direction z),0) = patch c f z := by
  rw [coordinates,exceptionalEq,hp,c.zero,map_zero]
  rfl

theorem normalized_ratios (hz : z ∈ (patch c f).source) :
    vector f (ratios f (c.direction z)) = normalized (lead f) (c.direction z) := by
  apply f.injective
  rw [vector,f.apply_symm_apply]
  exact Prod.ext (normalized_coordinate _ _ hz.2).symm rfl

def localPair (x : H r × ℂ) :=
  (B (x.2 • vector f x.1) (vector f x.1),x.2)

theorem pair_coord (x : H r × ℂ) (hx : pack x ∈ (patch c f).target) :
    pair c f B ((patch c f).symm (pack x)) = localPair f B x := by
  let y := (patch c f).symm (pack x)
  have hy : y ∈ (patch c f).source := (patch c f).map_target hx
  have eq : (ratios f (c.direction y),fun _ : Fin 1 => exceptionalEq c f y) =
      (x.1,fun _ : Fin 1 => x.2) := by
    apply (Slice.blocks r 1).symm.injective
    rw [← coordinates]
    exact (patch c f).right_inv hx
  have h1 : ratios f (c.direction y) = x.1 := congrArg Prod.fst eq
  have h2 : exceptionalEq c f y = x.2 := congrArg (fun w => w.2 0) eq
  change (B (c.e (c.proj y)) (normalized (lead f) (c.direction y)),exceptionalEq c f y) = _
  rw [radial c f hy,← normalized_ratios c f hy,h1,h2]
  rfl

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.good_residual
#print axioms KT3.CI.DP.Strict.pack_good
#print axioms KT3.CI.DP.Strict.pack_center
#print axioms KT3.CI.DP.Strict.normalized_ratios
#print axioms KT3.CI.DP.Strict.pair_coord
