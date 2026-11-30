Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 8). *)
Lemma NUM73X15 : 366492895224 = 366492895226 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
