import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset

/-!
# Order loss under a fixed twist

In a finite commutative group fix g of order a and an arbitrary twist y.
The primitive exponents are the units modulo a. For L = ord(g^u y) put
J = a / gcd(a,L). For each d dividing a, at most one fibre of reduction
modulo d can satisfy d ∣ J. This proves the probability bound used in
the moment and the divisor test, without independence assumptions.
-/

namespace PrescribedOrder

private theorem gcd_lcm_bound {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd a (Nat.lcm b c) ∣ Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left ha)
      (Nat.lcm_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha)),
      Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc),
      Nat.factorization_lcm hb hc,
      Nat.factorization_lcm (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha),
      Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  intro p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, inf_sup_left, le_refl]

private theorem loss_dvd {a b d : ℕ} (hd : d ∣ a) (h : d ∣ a / Nat.gcd a b) :
    Nat.gcd a b ∣ a / d := by
  rw [Nat.dvd_div_iff_mul_dvd hd, Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left a b)).mp h

variable {G : Type*} [CommGroup G] [Finite G]

/-- Two primitive powers of g suffering loss divisible by d have the same exponent mod d.
The assertion even holds for arbitrary natural exponents. -/
theorem cancellation {g y : G} {a d u v : ℕ} (hg : orderOf g = a) (hd : d ∣ a)
    (hu : d ∣ a / Nat.gcd a (orderOf (g ^ u * y)))
    (hv : d ∣ a / Nat.gcd a (orderOf (g ^ v * y))) :
    u ≡ v [MOD d] := by
  have ha : a ≠ 0 := hg ▸ (orderOf_pos g).ne'
  have h₁ : orderOf (g ^ u / g ^ v) ∣ a := by
    rw [orderOf_dvd_iff_pow_eq_one, div_pow, ← pow_mul', ← pow_mul',
        pow_mul, pow_mul, ← hg, pow_orderOf_eq_one, one_pow, one_pow, div_one]
  have h₂ : orderOf (g ^ u / g ^ v) ∣
      Nat.lcm (orderOf (g ^ u * y)) (orderOf (g ^ v * y)) := by
    rw [← mul_div_mul_right_eq_div (g ^ u) (g ^ v) y, div_eq_mul_inv]
    exact (Commute.all _ _).orderOf_mul_dvd_lcm.trans (by rw [orderOf_inv])
  have h₃ := (Nat.dvd_gcd h₁ h₂).trans
    ((gcd_lcm_bound ha (orderOf_pos _).ne' (orderOf_pos _).ne').trans
      (Nat.lcm_dvd (loss_dvd hd hu) (loss_dvd hd hv)))
  rw [orderOf_dvd_iff_pow_eq_one, div_pow, div_eq_one, ← pow_mul', ← pow_mul',
      pow_mul, pow_mul, pow_eq_pow_iff_modEq, orderOf_pow, hg,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd ha] at h₃
  exact h₃

/-- Exact uniform size of each unit fibre, stated without division. -/
theorem fibre_card {a d : ℕ} [NeZero a] [NeZero d] (hd : d ∣ a) (z : (ZMod d)ˣ) :
    d.totient * #{u | ZMod.unitsMap hd u = z} = a.totient := by
  let f := ZMod.unitsMap hd
  have hall : Set.MapsTo f (↑(univ : Finset (ZMod a)ˣ)) (↑(univ : Finset (ZMod d)ˣ)) :=
    fun _ _ => mem_univ _
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hd
  have hc := card_eq_sum_card_fiberwise hall
  have hf : ∀ x : (ZMod d)ˣ, #{u | f u = x} = #{u | f u = z} := fun x =>
    MonoidHom.card_fiber_eq_of_mem_range f (hsurj x) (hsurj z)
  simp only [hf, sum_const, smul_eq_mul, card_univ, ZMod.card_units_eq_totient] at hc
  exact hc.symm

/-- The fraction of exponents with specified loss is at most 1 / φ(d). -/
theorem twist_loss_bound {a d : ℕ} [NeZero a] [NeZero d] (g y : G)
    (hg : orderOf g = a) (hd : d ∣ a) :
    d.totient * #{u : (ZMod a)ˣ | d ∣ a / Nat.gcd a
      (orderOf (g ^ (u : ZMod a).val * y))} ≤ a.totient := by
  let S : Finset (ZMod a)ˣ := {u ∈ univ | d ∣ a / Nat.gcd a (orderOf (g ^ (u : ZMod a).val * y))}
  change d.totient * S.card ≤ a.totient
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  have hsub : S ⊆ {u ∈ (univ : Finset (ZMod a)ˣ) | ZMod.unitsMap hd u = ZMod.unitsMap hd v} := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩
    rw [ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.cast_eq_val,
      ZMod.natCast_eq_natCast_iff]
    exact cancellation (y := y) hg hd (mem_filter.mp hu).2 (mem_filter.mp hv).2
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans_eq (fibre_card hd _)

/-- Divisor-sum moment bound with arbitrary nonnegative real weights. For the paper
take D to be all divisors of a and w(d) the Jordan factor divided by φ(d). -/
theorem twist_weighted {a : ℕ} [NeZero a] (g y : G) (hg : orderOf g = a)
    (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ a) (w : ℕ → ℝ) (hw : ∀ d ∈ D, 0 ≤ w d) :
    (∑ u : (ZMod a)ˣ, ∑ d ∈ D with d ∣ a / Nat.gcd a
       (orderOf (g ^ (u : ZMod a).val * y)), (d.totient : ℝ) * w d)
      ≤ (a.totient : ℝ) * ∑ d ∈ D, w d := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d hd
  haveI : NeZero d := ⟨fun h => (NeZero.ne a) (Nat.eq_zero_of_zero_dvd (h ▸ hD d hd))⟩
  have h := twist_loss_bound g y hg (hD d hd)
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (d.totient : ℝ),
    ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (hw d hd)

end PrescribedOrder

#print axioms PrescribedOrder.cancellation
#print axioms PrescribedOrder.fibre_card
#print axioms PrescribedOrder.twist_loss_bound
#print axioms PrescribedOrder.twist_weighted
