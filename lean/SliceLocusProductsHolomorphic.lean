import SliceLocusProductsHomeomorph

/-! # Holomorphic transitions and first coordinates on the slice disks -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

open Metric
namespace Selection
variable {i : A.object ⟶ AX.object} {D : LineAtlas i (r+1)} {T : Opens X}
    (S : Selection D n T) (j : Fin S.count) (v : H r) {z : H n} {t : ℂ}

variable [T2Space Y] [ConnectedSpace Y] {bx : AX.Pure (n+(r+1))}
    (h : IsTransverse i bx D.s)


/-- Holomorphicity of pullbacks in the disk coordinates is computed in
the original admitted chart. -/
theorem diskChart_pull {q : H n × ℂ} (hq : q ∈ (S.diskChart j v h).target)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X → E}
    (hf : AX.Good f ((S.diskChart j v h).symm q).val) :
    AnalyticAt ℂ (fun u => f ((S.diskChart j v h).symm u).val) q := by
  let c := (S.prod j).c
  let g := S.diskMap j v
  obtain ⟨hx,_,_,hg,ha⟩ := S.disk_write j v h hq
  have hy : g q ∈ c.source := (S.prod j).domain_src (S.width j) hx
  have eq (u : H n × ℂ) (hu : u ∈ (S.diskChart j v h).target) :
      ((S.diskChart j v h).symm u).val = g u := S.diskParam_val j v h hu
  rw [eq q hq] at hf
  have hf' : AnalyticAt ℂ (f ∘ c.symm) ((c ∘ g) q) :=
    (Atlas.good_iff (S.prod j).ambient hy).mp hf
  apply (hf'.comp ha).congr
  filter_upwards [(S.diskChart j v h).open_target.eventually_mem hq,
    hg.eventually (c.open_source.eventually_mem hy)] with u hu hu'
  exact congrArg f ((c.left_inv hu').trans (eq u hu).symm)

theorem diskChart_transition (k : Fin S.count) {q : H n × ℂ}
    (hq : q ∈ (S.diskChart j v h).target)
    (hk : (S.diskChart j v h).symm q ∈ (S.diskChart k v h).source) :
    AnalyticAt ℂ (⇑(S.diskChart k v h) ∘ (S.diskChart j v h).symm) q :=
  S.diskChart_pull j v h hq (S.disk_coord_analytic k hk)

theorem diskChart_normal (k : Fin S.count) {q : H n × ℂ}
    (hq : q ∈ (S.diskChart j v h).target)
    (hk : (S.diskChart j v h).symm q ∈ (S.diskChart k v h).source) :
    let x := (S.diskChart j v h).symm q
    (S.diskChart k v h x).2 = D.factor (S.g k) (S.g j) x.val * q.2 := by
  intro x
  have hj : x.val ∈ S.domain j := (S.diskChart j v h).map_target hq
  have he : D.w (S.g j) x.val 0 = q.2 :=
    congrArg Prod.snd ((S.diskChart j v h).right_inv hq)
  change D.w (S.g k) x.val 0 = _
  rw [D.change (S.in_frame k hk) (S.in_frame j hj),Pi.smul_apply,smul_eq_mul,he]

end Selection

end KT3.CI
end
#print axioms KT3.CI.Selection.diskChart_pull
#print axioms KT3.CI.Selection.diskChart_transition
#print axioms KT3.CI.Selection.diskChart_normal
