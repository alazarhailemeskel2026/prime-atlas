import DCSize
import DCBinary
import DCCorrection
import DCGraph
import Mathlib.Data.Nat.Lattice

/-! Two-sided bounds and an effective form of Dainiak's asymptotic. -/
namespace DC

/-- Number of points sufficient for a partial order with exactly k ideals. -/
theorem small_order {k : ℕ} (hk : 0 < k) :
    HasOrder k (Nat.log 2 k + 16*Nat.sqrt (Nat.log 2 k) + 14) := by
  obtain ⟨W,hs,hu,hw⟩ := array_size (Nat.log 2 k)
  have h₁ := (Nat.le_log_iff_pow_le Nat.one_lt_two hk.ne').mp hs
  have h₂ := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hk.ne').mp hu
  obtain ⟨δ,d,he,hd⟩ := array_value h₁ h₂
  obtain ⟨P,inst,r,hr,hc,hn⟩ := correct δ (binary _ (d+1) (by omega) hd)
  exact ⟨P,inst,r,hr,hc.trans he.symm,by omega⟩

theorem graph_upper {k : ℕ} (hk : 0 < k) :
    HasGraph k (2*Nat.log 2 k + 32*Nat.sqrt (Nat.log 2 k) + 28) := by
  convert order_graph (small_order hk) using 1
  ring

/-- Least total number of vertices for a prescribed count. -/
noncomputable def B (k : ℕ) := sInf {n | HasGraph k n}

theorem realizes {k : ℕ} (hk : 0 < k) : HasGraph k (B k) :=
  Nat.sInf_mem (s := {n | HasGraph k n}) ⟨_,graph_upper hk⟩

theorem minimal {k n : ℕ} (h : HasGraph k n) : B k ≤ n :=
  Nat.sInf_le (s := {n | HasGraph k n}) h

/-- The finite bound holds even for k=1. -/
theorem bounds {k : ℕ} (hk : 0 < k) :
    2 * Nat.clog 2 k ≤ B k ∧
    B k ≤ 2*Nat.log 2 k + 32*Nat.sqrt (Nat.log 2 k) + 28 :=
  ⟨graph_lower_clog (realizes hk),minimal (graph_upper hk)⟩

theorem effective {b a k : ℕ} (ha : 0 < a) (h : 2^((30*a)^2) ≤ k)
    (hb : 2*Nat.clog 2 k ≤ b ∧ b ≤ 2*Nat.log 2 k + 32*Nat.sqrt (Nat.log 2 k) + 28) :
    2*Nat.clog 2 k ≤ b ∧ a*b ≤ (a+1)*(2*Nat.log 2 k) := by
  let y := Nat.log 2 k
  let s := Nat.sqrt y
  have he : 30*a ≤ s := Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le Nat.one_lt_two h)
  have hp : 1 ≤ s := by omega
  have hf : a*(32*s+28) ≤ 2*y :=
    calc
      a*(32*s+28) ≤ a*(60*s) := Nat.mul_le_mul_left a (by omega)
      _ = 2*((30*a)*s) := by ring
      _ ≤ 2*(s*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ ≤ 2*y := Nat.mul_le_mul_left _ (Nat.sqrt_le y)
  refine ⟨hb.1, ?_⟩
  calc
    a * b ≤ a*(2*y+32*s+28) := Nat.mul_le_mul_left _ hb.2
    _ = a*(2*y) + a*(32*s+28) := by ring
    _ ≤ a*(2*y) + 2*y := Nat.add_le_add_left hf _
    _ = (a+1)*(2*y) := by ring

/-- Given any reciprocal precision 1/a and k ≥ 2^((30a)^2), the minimal
order is between 2 log₂ k and (1+1/a)·2 log₂ k. Both roundings go inward. -/
theorem dainiak {a k : ℕ} (ha : 0 < a) (h : 2^((30*a)^2) ≤ k) :
    2*Nat.clog 2 k ≤ B k ∧ a * B k ≤ (a+1)*(2*Nat.log 2 k) := by
  exact effective ha h (bounds ((Nat.pow_pos (by decide : 0 < 2)).trans_le h))

#print axioms small_order
#print axioms bounds
#print axioms dainiak

end DC

