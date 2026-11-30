(* ================================================================= *)
(* Phase 71 (companion): NUM71a, 448515424898 = 2 * 224257712447 + 4, the             *)
(* hGRIND_even bridge of the TOP24 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind39c15.

Lemma E71aS : 224257712447 = 1048576 * 213868 + 860479.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT71aS : 860479 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D71aS : 224257712447 / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71aS E71aS). Qed.
Lemma M71aS : 224257712447 mod 1048576 = 860479.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71aS E71aS). Qed.

Lemma R71a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R71a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R71a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E71a : 860479 + 860479 + 4 = 1048576 + 672386.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E71a2 : 213868 + 213868 + 1 = 427737.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM71a : 448515424898 = 2 * 224257712447 + 4.
Proof.
  rewrite (Nat.div_mod_eq 448515424898 1048576) at 1.
  rewrite D71aX, M71aX.
  rewrite R71a0.
  rewrite (Nat.div_mod_eq 224257712447 1048576).
  rewrite D71aS, M71aS.
  rewrite R71a1.
  rewrite E71a.
  rewrite (R71a2 1048576 (213868 + 213868) 672386).
  rewrite E71a2.
  reflexivity.
Qed.
