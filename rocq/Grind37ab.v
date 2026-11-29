(* ================================================================= *)
(* Phase 69 (companion): NUM69a, 105259407754 = 2 * 52629703875 + 4, the             *)
(* hGRIND_even bridge of the TOP23 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind37c15.

Lemma E69aS : 52629703875 = 1048576 * 50191 + 625859.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69aS : 625859 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69aS : 52629703875 / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69aS E69aS). Qed.
Lemma M69aS : 52629703875 mod 1048576 = 625859.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69aS E69aS). Qed.

Lemma R69a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R69a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R69a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E69a : 625859 + 625859 + 4 = 1048576 + 203146.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM69a : 105259407754 = 2 * 52629703875 + 4.
Proof.
  rewrite (Nat.div_mod_eq 105259407754 1048576) at 1.
  rewrite D69aX, M69aX.
  rewrite R69a0.
  rewrite (Nat.div_mod_eq 52629703875 1048576).
  rewrite D69aS, M69aS.
  rewrite R69a1.
  rewrite E69a.
  rewrite R69a2.
  reflexivity.
Qed.
