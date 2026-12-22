import DPKPSurfaceEuler
import DPKPThroughCut

/-! # Integrality and additivity of the surface intersection used in KP 2.2(ii) -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X]

theorem unit_step (b : T.A.Pure 2) (g : T.L.data.Metric) (hg : g.IsPositive)
    (D : Picard.Classes T.A.object) (t : ℤ) :
    surfaceEuler T D t - surfaceEuler T D (t-1) = surfaceDegree T D := by
  obtain ⟨k,hk⟩ := high_cut (T := T) (n := 0) b g hg
  obtain ⟨S,C,h₂,hc,hs,hn⟩ := hk k le_rfl
  obtain ⟨S',C',h₂',hc',hs',hn'⟩ := hk (k+1) (by omega)
  have a (u : ℤ) := surface_difference (T := T) C D (u-1)
  have a' (u : ℤ) : surfaceEuler T D u - surfaceEuler T D (u-1-k) =
      algebraicDegree C'.small (Intersection.restrictLine C'.i D) := by
    rw [show u-1-(k:ℤ) = u-((k+1 : ℕ) : ℤ) by omega]
    exact surface_difference (T := T) C' D u
  have e := a 1
  have f := a' 1
  simp only [sub_self] at e f
  have i := a t
  have j := a' t
  unfold surfaceDegree
  omega

variable (b : T.A.Pure 2) (g : T.L.data.Metric) (hg : g.IsPositive)
include b hg

theorem surface_scale (D : Picard.Classes T.A.object) {S : Stage} [T2Space S.X]
    [CompactSpace S.X] [SecondCountableTopology S.X] [ConnectedSpace S.X] {k : ℕ}
    (C : Cut S (⟨T.X,T.A,Line.power T.L k⟩ : Stage) 1) :
    algebraicDegree C.small (Intersection.restrictLine C.i D) =
      (k : ℤ) * surfaceDegree T D := by
  have e (j : ℕ) : surfaceEuler T D j - surfaceEuler T D 0 = j * surfaceDegree T D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := unit_step (T := T) b g hg D (j+1)
      rw [add_sub_cancel_right] at h
      rw [Nat.cast_succ,add_mul,one_mul]
      omega
  rw [← surface_difference (T := T) C D k,sub_self,e]

theorem surface_add (D E : Picard.Classes T.A.object) :
    surfaceDegree T (D+E) = surfaceDegree T D + surfaceDegree T E := by
  obtain ⟨k,hk⟩ := high_cut (T := T) (n := 0) b g hg
  obtain ⟨S,C,h₂,hc,hs,hn⟩ := hk (k+1) (by omega)
  apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℤ) ≠ 0 by omega)
  rw [mul_add,← surface_scale b g hg _ C,← surface_scale b g hg _ C,
    ← surface_scale b g hg _ C,map_add,map_add]

theorem surface_total (hd : Degree.top (S := T) b = 1) :
    surfaceDegree T (Line.cl T.L) = 1 := by
  have a := leading (T := T) (n := 1) b g hg 2
  rw [hd] at a
  have eq (t : ℤ) :
      surfaceEuler T (Line.cl T.L) t =
        euler T.A 2 ((t+1) • Line.cl T.L) - euler T.A 2 (t • Line.cl T.L) := by
    rw [surfaceEuler,add_smul,one_smul,add_comm (t • Line.cl T.L)]
    rfl
  rw [surfaceDegree,eq,eq]
  simp only [back,chiPower] at a
  apply (Int.cast_injective (α := ℂ))
  rw [Int.cast_sub,Int.cast_sub,Int.cast_sub,Int.cast_one]
  exact a

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.surface_scale
#print axioms KT3.CI.DP.Hilbert.surface_add
#print axioms KT3.CI.DP.Hilbert.surface_total
