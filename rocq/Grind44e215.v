Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 292). *)
Lemma NUM76X642 : 109889496 = 2 * 11212486 + 87464524.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
