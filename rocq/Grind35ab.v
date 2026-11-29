(* ================================================================= *)
(* Phase 67 (companion): NUM67a, 23522070578 = 2 * 11761035287 + 4, the             *)
(* hGRIND_even bridge of the TOP20 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind35c15.

Lemma E67aS : 11761035287 = 1048576 * 11216 + 206871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT67aS : 206871 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D67aS : 11761035287 / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67aS E67aS). Qed.
Lemma M67aS : 11761035287 mod 1048576 = 206871.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67aS E67aS). Qed.

Lemma R67a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R67a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R67a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E67a : 206871 + 206871 + 4 = 413746.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E67a2 : 11216 + 11216 = 22432.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM67a : 23522070578 = 2 * 11761035287 + 4.
Proof.
  rewrite (Nat.div_mod_eq 23522070578 1048576) at 1.
  rewrite D67aX, M67aX.
  rewrite R67a0.
  rewrite (Nat.div_mod_eq 11761035287 1048576).
  rewrite D67aS, M67aS.
  rewrite R67a1.
  rewrite E67a.
  rewrite E67a2.
  reflexivity.
Qed.
