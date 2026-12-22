import ANNS.ChapterIII.BlowupIncidence
import ANNS.ChapterIII.BlowupHypersurface
import AmbientIdealCoordinates

/-! # §2.1. Coordinates around the center and equations on the blow-up

The distinguished projective frame e selects the tangent line of the
curve. The frame f may be arbitrary, so the factorization holds over
the whole exceptional divisor, including the other directions. -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X} {r m : ℕ}

def Adapted (c : Center A p r) (e : ProjectiveAtlas.Frame (H (r+1)) r)
    (w : X → H r) : Prop :=
  ∀ x ∈ c.e.source, rest e (c.e x) = w x

theorem reindex (h : m = r+1)
    (a : OpenPartialHomeomorph X (H m)) (ha : A.Admits ⟨m,a⟩)
    (hp : p ∈ a.source) (hz : a p = 0) (e : ProjectiveAtlas.Frame (H m) r)
    {w : X → H r} (he : ∀ x ∈ a.source, rest e (a x) = w x) :
    ∃ (c : Center A p r) (d : ProjectiveAtlas.Frame (H (r+1)) r),
      c.e.source = a.source ∧ Adapted c d w := by
  subst m
  exact ⟨⟨a,ha,hp,hz⟩,e,rfl,he⟩

theorem adapted_center (b : A.Pure (1+r)) {U : Set X} (hu : U ∈ 𝓝 p)
    {w : X → H r} (hw : A.Good w p) (hz : w p = 0)
    (hd : Function.Surjective (fderiv ℂ (w ∘ (b.coord p).symm) (b.coord p p))) :
    ∃ (c : Center A p r) (e : ProjectiveAtlas.Frame (H (r+1)) r),
      c.e.source ⊆ U ∧ Adapted c e w := by
  obtain ⟨a,ha,hp,hs,h0,he⟩ := LocalChoice.vector_chart b hu hw hz hd
  let d : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let e := (Slice.blocks 1 r).trans (d.prodCongr (ContinuousLinearEquiv.refl ℂ (H r)))
  obtain ⟨c,f,hcf,hf⟩ := reindex (Nat.add_comm 1 r) a ha hp h0 e (w := w) he
  exact ⟨c,f,hcf.symm ▸ hs,hf⟩

variable [T1Space X] (c : Center A p r)
    (e f : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} {z : c.space}

def patch : OpenPartialHomeomorph c.space (H (r+1)) :=
  c.inner.trans (coord (basis r) f)

theorem admitted_patch : c.atlas.Admits ⟨r+1,patch c f⟩ :=
  pull_chart c.inner (fun _ => c.inner_hol) (fun _ => c.inner_inv) (admitted (basis r) f)

theorem mem_patch : z ∈ (patch c f).source ↔
    z ∈ c.inner.source ∧ c.direction z ∈ window f := Iff.rfl

theorem cover_inner (h : z ∈ c.inner.source) :
    ∃ f : ProjectiveAtlas.Frame (H (r+1)) r, z ∈ (patch c f).source := by
  obtain ⟨j,hj⟩ := ProjectiveAtlas.cover (basis r) (c.direction z)
  exact ⟨frame (basis r) j,h,hj⟩

def exceptionalEq (z : c.space) := lead f (c.e (c.proj z))

def equations (z : c.space) := rest e (normalized (lead f) (c.direction z))

theorem good_exceptional (hz : z ∈ (patch c f).source) :
    c.atlas.Good (exceptionalEq c f) z :=
  ((c.good (c.in_inner.mp hz.1)).comp (c.regular z)).postcomp ((lead f).analyticAt _)

theorem good_equations (hz : z ∈ (patch c f).source) :
    c.atlas.Good (equations c e f) z :=
  ((good_normalized (basis r) f (p := c.direction z) hz.2).comp
    (F := c.direction) (c.direction_regular hz.1)).postcomp
    ((rest e).analyticAt _)

theorem radial (hz : z ∈ (patch c f).source) :
    c.e (c.proj z) = exceptionalEq c f z • normalized (lead f) (c.direction z) := by
  unfold exceptionalEq
  rw [← c.chart_proj]
  exact factor (basis r) (z := c.inner z) (e := f) hz.2

theorem exceptional_iff (hz : z ∈ (patch c f).source) :
    exceptionalEq c f z = 0 ↔ c.proj z = p := by
  constructor
  · intro h
    apply (c.eq_iff (c.in_inner.mp hz.1)).mp
    rw [radial c f hz,h,zero_smul]
  intro h
  rw [exceptionalEq,h,c.zero,map_zero]

theorem pull_equations (hw : Adapted c e w) (hz : z ∈ (patch c f).source) :
    w (c.proj z) = exceptionalEq c f z • equations c e f z := by
  rw [← hw _ (c.in_inner.mp hz.1),radial c f hz,map_smul]
  rfl

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.reindex
#print axioms KT3.CI.DP.Strict.adapted_center
#print axioms KT3.CI.DP.Strict.admitted_patch
#print axioms KT3.CI.DP.Strict.mem_patch
#print axioms KT3.CI.DP.Strict.cover_inner
#print axioms KT3.CI.DP.Strict.good_exceptional
#print axioms KT3.CI.DP.Strict.good_equations
#print axioms KT3.CI.DP.Strict.radial
#print axioms KT3.CI.DP.Strict.exceptional_iff
#print axioms KT3.CI.DP.Strict.pull_equations
