Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 898). *)
Lemma NUM78X743 : 95402474 = 95402476 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
