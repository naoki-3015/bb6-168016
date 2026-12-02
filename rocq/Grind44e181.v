Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 261). *)
Lemma NUM76X466 : 128472854 = 2 * 109479 + 128253896.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
