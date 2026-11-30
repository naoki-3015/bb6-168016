Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 5). *)
Lemma NUM73X10 : 366492895226 = 366492895228 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
