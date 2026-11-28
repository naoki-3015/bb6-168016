(* ================================================================= *)
(* Phase 63 (companion): NUM64a, 2439552172 = 2 * 1219776084 + 4, the             *)
(* hGRIND_even bridge of the TOP17 closings, by div/mod            *)
(* decomposition (the NUM60a pattern).  The sum side is            *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each      *)
(* summand separately, and the parts are recombined with           *)
(* variable-only ring lemmas plus one small eqb step.              *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind32c15.

Lemma E64aS : 1219776084 = 1048576 * 1163 + 282196.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT64aS : 282196 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D64aS : 1219776084 / 1048576 = 1163.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64aS E64aS). Qed.
Lemma M64aS : 1219776084 mod 1048576 = 282196.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64aS E64aS). Qed.

Lemma R64a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R64a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R64a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E64a : 282196 + 282196 + 4 = 564396.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E64a2 : 1163 + 1163 = 2326.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM64a : 2439552172 = 2 * 1219776084 + 4.
Proof.
  rewrite (Nat.div_mod_eq 2439552172 1048576) at 1.
  rewrite D64aX, M64aX.
  rewrite R64a0.
  rewrite (Nat.div_mod_eq 1219776084 1048576).
  rewrite D64aS, M64aS.
  rewrite R64a1.
  rewrite E64a.
  rewrite E64a2.
  reflexivity.
Qed.
