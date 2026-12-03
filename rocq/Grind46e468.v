Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 436). *)
Lemma NUM78X716 : 1287173521 = 1287173523 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
