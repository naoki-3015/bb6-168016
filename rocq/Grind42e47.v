Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 140). *)
Lemma NUM74X660 : 564155996 = 564155998 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
