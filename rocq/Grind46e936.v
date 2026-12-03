Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 858). *)
Lemma NUM78X2674 : 113237226 = 113237228 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
