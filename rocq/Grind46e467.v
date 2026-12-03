Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 435). *)
Lemma NUM78X715 : 1287173523 = 1287173525 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
