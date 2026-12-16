import Twist

open Finset

/-!
# Power and twist estimates

For a fixed set of primes let P(d) and Q(d) be the normalized positive
cyclotomic weights for a base and its r-th power. Before normalization,
the sums over divisors coincide because (x^r)^n = x^(nr). The equality
for these arithmetic weights is taken as a hypothesis. No number fields
or cyclotomic polynomials are formalized in this module.

The twisted power theorem gives the finite convolution in Section 13 after fixing
the second root of unity. Multiplying the resulting bound by the descent
cost and averaging over that second root are steps in the paper.
-/

namespace PrescribedOrder

/-- The preimages of ℓ under the order map x ↦ x^r. -/
def powerOrders (ℓ r : ℕ) : Finset ℕ :=
  (ℓ*r).divisors.filter fun d => d / d.gcd r = ℓ

private theorem reduced_order_dvd {n d r : ℕ} (hr : 0 < r) :
    d / d.gcd r ∣ n ↔ d ∣ n * r := by
  have hid : d / d.gcd r * r = d.lcm r := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right d hr)
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left d r), Nat.gcd_mul_lcm]
  rw [← Nat.mul_dvd_mul_iff_right hr, hid, Nat.lcm_dvd_iff]
  exact and_iff_left (Nat.dvd_mul_left r n)

variable {A : Type*} [AddCancelCommMonoid A]

/-- Recover each powered term from its divisor sums. Applied to positive
valuations, the hypothesis comes from ∏_{d | n} Φ_d(x) = x^n - 1. -/
theorem power_transform {r : ℕ} (hr : 0 < r) (P Q : ℕ → A)
    (hs : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, Q i = ∑ d ∈ (n*r).divisors, P d)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Q ℓ = ∑ d ∈ powerOrders ℓ r, P d := by
  induction ℓ using Nat.strong_induction_on with
  | h n ih =>
    have hp := Nat.mul_pos hℓ hr
    let f := fun d : ℕ => d / d.gcd r
    have hmap : ∀ d ∈ (n*r).divisors, f d ∈ n.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(reduced_order_dvd hr).mpr
        (Nat.mem_divisors.mp hd).1, hℓ.ne'⟩
    have hf : ∀ j ∈ n.divisors, ((n*r).divisors.filter fun d => f d = j)
        = powerOrders j r := by
      intro j hj
      have hjd := (Nat.mem_divisors.mp hj).1
      have hjp := Nat.pos_of_dvd_of_pos hjd hℓ
      ext d
      simp only [powerOrders, mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, he⟩
        exact ⟨⟨(reduced_order_dvd hr).mp (dvd_of_eq he), (Nat.mul_pos hjp hr).ne'⟩, he⟩
      · rintro ⟨⟨hd, _⟩, he⟩
        exact ⟨⟨hd.trans (Nat.mul_dvd_mul hjd (dvd_refl r)), hp.ne'⟩, he⟩
    have hsum : (∑ i ∈ n.divisors, Q i) =
        ∑ i ∈ n.divisors, ∑ d ∈ powerOrders i r, P d := by
      rw [hs n hℓ, ← sum_fiberwise_of_maps_to hmap P]
      exact sum_congr rfl (fun j hj => congrArg (fun S => S.sum P) (hf j hj))
    rw [← Nat.cons_self_properDivisors hℓ.ne', sum_cons, sum_cons] at hsum
    have hrest : (∑ i ∈ n.properDivisors, Q i) =
        ∑ i ∈ n.properDivisors, ∑ d ∈ powerOrders i r, P d := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨hid,hlt⟩ := Nat.mem_properDivisors.mp hi
      exact ih i hlt (Nat.pos_of_dvd_of_pos hid hℓ)
    rw [hrest] at hsum
    exact add_right_cancel hsum

theorem power_degrees {r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    r * ℓ.totient = ∑ d ∈ powerOrders ℓ r, d.totient := by
  apply power_transform hr Nat.totient (fun j => r * j.totient) _ ℓ hℓ
  intro n _
  rw [← mul_sum, Nat.sum_totient, Nat.sum_totient, Nat.mul_comm]


/-- A majorant on multiples controls all positive integer powers, with
normalization by degree and height. P and Q denote normalized weights for
a base and its r-th power. The divisor identity is the arithmetic input. -/
theorem power_bound {r ℓ u : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ) (hu : u ∣ ℓ)
    (P Q : ℕ → ℝ)
    (hs : ∀ n : ℕ, 0 < n →
      ∑ i ∈ n.divisors, ((r * i.totient : ℕ) : ℝ) * Q i =
      ∑ d ∈ (n*r).divisors, (d.totient : ℝ) * P d)
    (K : ℝ) (hK : ∀ d : ℕ, 0 < d → u ∣ d → P d ≤ K) : Q ℓ ≤ K := by
  have hpos : (0 : ℝ) < ((r * ℓ.totient : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hr (Nat.totient_pos.mpr hℓ))
  apply le_of_mul_le_mul_left _ hpos
  have he := power_transform hr (fun j => (j.totient : ℝ) * P j)
    (fun i => ((r * i.totient : ℕ) : ℝ) * Q i) hs ℓ hℓ
  dsimp only at he
  rw [he, power_degrees hr hℓ, Nat.cast_sum, sum_mul]
  refine sum_le_sum ?_
  intro d hd
  obtain ⟨hdiv, hrfl⟩ := mem_filter.mp hd
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdiv).1 (Nat.mul_pos hℓ hr)
  have hl : ℓ ∣ d := hrfl ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d r)
  exact mul_le_mul_of_nonneg_left (hK d hd0 (hu.trans hl)) (Nat.cast_nonneg _)


/-- The finite convolution behind the maximal estimate. This is uniform
in the exponent r, and in every second factor y. The only numerical
inputs are the divisor identities and an upper bound over multiples. -/
theorem twisted_power_bound {G : Type*} [CommGroup G] [Finite G]
    {a r : ℕ} [NeZero a] (g y : G) (hg : orderOf g = a) (hr : 0 < r)
    (P Q F : ℕ → ℝ)
    (hs : ∀ n : ℕ, 0 < n →
      ∑ i ∈ n.divisors, ((r * i.totient : ℕ) : ℝ) * Q i =
      ∑ d ∈ (n*r).divisors, (d.totient : ℝ) * P d)
    (hF : ∀ u, 0 ≤ F u)
    (hK : ∀ u d : ℕ, 0 < d → u ∣ d → P d ≤ F u) :
    (∑ e : (ZMod a)ˣ, Q (orderOf (g ^ (e : ZMod a).val * y))) ≤
      (a.totient : ℝ) * ∑ j ∈ a.divisors, F (a/j) / j.totient := by
  let w := fun j : ℕ => F (a/j) / j.totient
  have hw : ∀ j, 0 ≤ w j := fun j => div_nonneg (hF _) (Nat.cast_nonneg _)
  refine le_trans ?_ (twist_weighted g y hg a.divisors
    (fun j hj => (Nat.mem_divisors.mp hj).1) w (fun j _ => hw j))
  refine sum_le_sum ?_
  intro e _
  let ℓ := orderOf (g ^ (e : ZMod a).val * y)
  let J := a / a.gcd ℓ
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have hd := Nat.gcd_dvd_left a ℓ
  have hdJ : J ∣ a := Nat.div_dvd_of_dvd hd
  have hJ := Nat.pos_of_dvd_of_pos hdJ ha
  have hu : a / J ∣ ℓ := by
    rw [show a / J = a.gcd ℓ from Nat.div_div_self hd ha.ne']
    exact Nat.gcd_dvd_right _ _
  have hm : J ∈ a.divisors.filter (fun j => j ∣ J) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdJ, ha.ne'⟩, dvd_refl J⟩
  have hb := power_bound hr (orderOf_pos _) hu P Q hs (F (a/J)) (hK (a/J))
  have hpos : (0 : ℝ) < J.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hJ)
  have hval : F (a/J) = (J.totient : ℝ) * w J := (mul_div_cancel₀ _ hpos.ne').symm
  refine hb.trans (hval.le.trans ?_)
  exact single_le_sum (f := fun j : ℕ => (j.totient : ℝ) * w j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)) hm


/-- The common modulus for a divisor p of an original order n. Set t=p±1
after the two-actions reduction. The conclusion includes both losses of w
and the random cancellation J, without any coprimality assumption. -/
theorem common_modulus {v w L n t : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hvdiv : v ∣ n) (ht : L / L.gcd w ∣ t) :
    let a := v / v.gcd w
    let J := a / a.gcd L
    let c := a / J
    let r := c / c.gcd w
    J ∣ n ∧ r ∣ n ∧ r ∣ t ∧ v ≤ w * w * J * r := by
  intro a J c r
  have hgv := Nat.gcd_dvd_left v w
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hv hgv) (Nat.gcd_pos_of_pos_right _ hw)
  have ha' : a ∣ n := (Nat.div_dvd_of_dvd hgv).trans hvdiv
  have hgc := Nat.gcd_dvd_left a L
  have hJ : J ∣ a := Nat.div_dvd_of_dvd hgc
  have hc : c = a.gcd L := Nat.div_div_self hgc ha.ne'
  have hc' : c ∣ L := hc ▸ Nat.gcd_dvd_right _ _
  have hgr := Nat.gcd_dvd_left c w
  refine ⟨hJ.trans ha', (Nat.div_dvd_of_dvd hgr).trans
    ((Nat.div_dvd_of_dvd hJ).trans ha'), ?_, ?_⟩
  · exact (reduced_order_dvd hw).mpr (hc'.trans ((reduced_order_dvd hw).mp ht))
  have h1 := Nat.le_of_dvd hw (Nat.gcd_dvd_right v w)
  have h2 := Nat.le_of_dvd hw (Nat.gcd_dvd_right c w)
  calc
    v = v.gcd w * a := (Nat.mul_div_cancel' hgv).symm
    _ = v.gcd w * (J * c) := by rw [show J * c = a from Nat.mul_div_cancel' hJ]
    _ = v.gcd w * (J * (c.gcd w * r)) := by
      rw [show c.gcd w * r = c from Nat.mul_div_cancel' hgr]
    _ ≤ w * (J * (w * r)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
    _ = w * w * J * r := by rw [← Nat.mul_assoc J, Nat.mul_comm J, ← Nat.mul_assoc, ← Nat.mul_assoc]

#print axioms PrescribedOrder.common_modulus
#print axioms PrescribedOrder.twisted_power_bound
#print axioms PrescribedOrder.power_bound
#print axioms PrescribedOrder.power_transform
#print axioms PrescribedOrder.power_degrees
end PrescribedOrder
