Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 259). *)
Lemma NUM76X464 : 128472856 = 128472858 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
