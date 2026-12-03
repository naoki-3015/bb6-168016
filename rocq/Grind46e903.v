Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 828). *)
Lemma NUM78X1392 : 129539660 = 129539661 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
